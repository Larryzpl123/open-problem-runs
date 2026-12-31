# repeats each slab until every block is finished
for s in "0.2 0.2589" "0.15 0.2" "0.11 0.15" "0.08 0.11" "0.06 0.08" "0.045 0.06" "0.035 0.045" "0.025 0.035" "0.018 0.025"; do
  until python3 search.py $s 60 | tee -a run.log | grep -q "unfinished 0"; do :; done
done
