#!/bin/sh
# Download the experiment data (input kernels, NVIDIA's optimizer outputs, contracts, verdicts, GPU and fuzz
# results) from https://huggingface.co/datasets/vxnuaj/TIV-data and unpack it into experiments/.
set -e
cd "$(dirname "$0")/.."
URL=https://huggingface.co/datasets/vxnuaj/TIV-data/resolve/main/experiments.tar.gz
curl -fL --retry 3 -o experiments.tar.gz "$URL"
tar -xzf experiments.tar.gz
rm experiments.tar.gz
echo "experiments/ ready ($(find experiments -type f | wc -l | tr -d ' ') files)"
