# second check of all boxes, 4 processes
export OPENBLAS_NUM_THREADS=1
for s in "0.2 0.2589" "0.15 0.2" "0.11 0.15" "0.08 0.11" "0.06 0.08" "0.045 0.06" "0.035 0.045" "0.025 0.035" "0.018 0.025"; do for i in $(seq 0 15); do echo "$s $i 16"; done; done | xargs -P 4 -L 1 python3 recheck.py > recheck.log
