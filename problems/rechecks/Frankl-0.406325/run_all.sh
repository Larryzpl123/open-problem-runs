#!/bin/sh
# Usage: put (or link) the unpacked certificate.zip here under the name "cert", then: sh run_all.sh
# Needs python3 with numpy, scipy, python-flint, and g++. No program of the certificate is run; its files are read as numbers.
set -e
python3 -c "import numpy, scipy, flint"
g++ -O3 -march=native -shared -fPIC -o kfull.so kfull.cpp
g++ -O2 -frounding-math -ffp-contract=off -o coverI coverI.cpp
g++ -O2 -frounding-math -ffp-contract=off -o cov91 cov91.cpp
N=cert/research/work/E1-open-exploration/next/tail/v406325
mkdir -p out
python3 pair.py 1 200 > out/pair.txt
python3 kfull.py 3e-7 6e-7 > out/kfull.txt
python3 osec.py 0 1 > out/osec.txt
python3 kern.py gram mark signed > out/kern.txt
python3 books.py > out/books.txt
python3 pairs.py > out/pairs.txt
for i in 1 2 3 4 5 6 7; do python3 rig$i.py > out/rig$i.txt; done
python3 avg10.py 2000 > out/avg10.txt
for p in ten2 eq81 gramlow table tail1 sec12; do python3 $p.py > out/$p.txt; done   # ten2 reads out/osec.txt
python3 tailP.py 1 60 > out/tailP.txt
./cov91 $N/labelsT.txt 0 1 > out/cov91.txt
./coverI $N/labelsT.txt 0 1 > out/coverT.txt
./coverI $N/labelsP.txt 0 1 > out/coverP.txt
