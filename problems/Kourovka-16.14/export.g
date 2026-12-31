# Exports a power-conjugate presentation of each group, for table_check.c.
# Usage: gap -q -A --nointeract -c 'ORD:=256; A:=1; B:=56092; OUT:="p.txt";' export.g
# One line per group: order id n, then for i = 1..n the element g_i^2 followed by
# g_j^(g_i) for j = i+1..n. An element is a bitmask: bit k-1 is the exponent of g_k.
LoadPackage("smallgrp", false);
f := OutputTextFile(OUT, false);
SetPrintFormattingStatus(f, false);
code := function(P, x)
  local e; e := ExponentsOfPcElement(P, x);
  return Sum([1..Length(P)], k -> e[k]*2^(k-1));
end;
for i in [A..B] do
  G := SmallGroup(ORD, i);
  P := Pcgs(G); n := Length(P);
  if ForAny(RelativeOrders(P), r -> r <> 2) then Error("relative order"); fi;
  PrintTo(f, ORD, " ", i, " ", n);
  for a in [1..n] do
    PrintTo(f, " ", code(P, P[a]^2));
    for b in [a+1..n] do PrintTo(f, " ", code(P, P[b]^P[a])); od;
  od;
  PrintTo(f, "\n");
od;
CloseStream(f);
QUIT;
