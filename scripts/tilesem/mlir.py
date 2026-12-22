"""Parser for MLIR generic form as printed by `cuda-tile-opt --mlir-print-op-generic` (v13.5.0).

Produces a tree of Op/Region/Block objects. Attributes are kept as raw text (`Op.attrs`) and decoded
on demand by the interpreter, so the parser does not need to know every attribute grammar.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field


@dataclass
class Block:
    args: list[tuple[str, str]] = field(default_factory=list)  # (name, type)
    ops: list["Op"] = field(default_factory=list)


@dataclass
class Region:
    blocks: list[Block] = field(default_factory=list)


@dataclass
class Op:
    name: str                      # e.g. "cuda_tile.addi"
    results: list[str]             # result value names, expanded ("%5#0", "%5#1") for multi-result
    operands: list[str]
    attrs: str                     # raw text inside <{...}>, "" if none
    in_types: list[str]
    out_types: list[str]
    regions: list[Region] = field(default_factory=list)

    @property
    def short(self) -> str:
        return self.name.split(".", 1)[1] if "." in self.name else self.name


def split_top(s: str, sep: str = ",") -> list[str]:
    """Split on `sep` at nesting depth 0 for (), <>, [], {}."""
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "(<[{":
            depth += 1
        elif ch in ")>]}":
            depth -= 1
        if ch == sep and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        out.append("".join(cur).strip())
    return out


def _match_close(s: str, i: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    for j in range(i, len(s)):
        if s[j] == open_ch:
            depth += 1
        elif s[j] == close_ch:
            depth -= 1
            if depth == 0:
                return j
    raise ValueError(f"unbalanced {open_ch} in {s[:120]}")


def _parse_types(sig: str) -> tuple[list[str], list[str]]:
    sig = sig.strip()
    if "->" not in sig:
        return [], []
    # input list is a parenthesized group at the start
    j = _match_close(sig, 0, "(", ")")
    ins = split_top(sig[1:j])
    rest = sig[j + 1:].strip()
    assert rest.startswith("->"), sig
    rest = rest[2:].strip()
    if rest.startswith("(") and rest.endswith(")") and _match_close(rest, 0, "(", ")") == len(rest) - 1:
        outs = split_top(rest[1:-1])
    else:
        outs = [rest] if rest else []
    return ins, outs


_HEAD = re.compile(r'^(?:(%[\w]+)(?::(\d+))?\s*=\s*)?"([\w.$]+)"\((.*?)\)(.*)$')


def _parse_header(line: str):
    m = _HEAD.match(line)
    if not m:
        raise ValueError(f"cannot parse op line: {line[:160]}")
    res, nres, name, operands, rest = m.groups()
    rest = rest.strip()
    attrs = ""
    if rest.startswith("<{"):
        j = _match_close(rest, 0, "{", "}")
        attrs = rest[2:j]
        rest = rest[j + 2:].strip()  # skip "}>"
    results = []
    if res:
        n = int(nres) if nres else 1
        results = [res] if n == 1 else [f"{res}#{k}" for k in range(n)]
    ops = [o.strip() for o in split_top(operands)] if operands.strip() else []
    return results, name, ops, attrs, rest


def parse(text: str) -> Op:
    lines = [l.strip() for l in text.splitlines()]
    lines = [l for l in lines if l and not l.startswith("//") and not l.startswith("#loc")]
    lines = [re.sub(r"\s*loc\([^)]*\)\s*$", "", l) for l in lines]
    pos = 0

    def parse_op() -> Op:
        nonlocal pos
        line = lines[pos]
        pos += 1
        results, name, operands, attrs, rest = _parse_header(line)
        regions = []
        if rest.startswith("({"):
            while True:
                region = Region([parse_block()])
                regions.append(region)
                closing = lines[pos]
                pos += 1
                if closing.startswith("}, {"):
                    continue
                assert closing.startswith("})"), closing
                rest = closing[2:].strip()
                break
        if rest.startswith(":"):
            rest = rest[1:]
        ins, outs = _parse_types(rest)
        return Op(name, results, operands, attrs, ins, outs, regions)

    def parse_block() -> Block:
        nonlocal pos
        blk = Block()
        if pos < len(lines) and lines[pos].startswith("^"):
            m = re.match(r"\^\w+\((.*)\):$", lines[pos])
            if m and m.group(1).strip():
                for a in split_top(m.group(1)):
                    n, t = a.split(":", 1)
                    blk.args.append((n.strip(), t.strip()))
            pos += 1
        while pos < len(lines) and not lines[pos].startswith("}"):
            blk.ops.append(parse_op())
        return blk

    root = parse_op()
    return root


def find_entry(root: Op) -> Op:
    stack = [root]
    while stack:
        op = stack.pop()
        if op.name == "cuda_tile.entry":
            return op
        for r in op.regions:
            for b in r.blocks:
                stack.extend(b.ops)
    raise ValueError("no cuda_tile.entry found")
