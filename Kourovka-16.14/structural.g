# Method 1: GAP's own group algorithms.
# Usage: gap -q -A --nointeract -c 'ORD:=256; A:=1; B:=56092; OUT:="s.txt";' structural.g
# (-A skips optional packages; SmallGrp is loaded explicitly)
# One line per group: order id hyp d z
#   hyp = 1 iff every involution is central
#   d   = rank of G/G^2 (= minimal number of generators, as Phi(G) = G^2)
#   z   = rank of Z(G)
LoadPackage("smallgrp", false);
f := OutputTextFile(OUT, false);
SetPrintFormattingStatus(f, false);
for i in [A..B] do
  G := SmallGroup(ORD, i);
  C := Centre(G);
  hyp := 1;
  for c in ConjugacyClasses(G) do
    if Order(Representative(c)) = 2 and Size(c) > 1 then hyp := 0; break; fi;
  od;
  PrintTo(f, ORD, " ", i, " ", hyp, " ", RankPGroup(G), " ",
          Length(AbelianInvariants(C)), "\n");
od;
CloseStream(f);
QUIT;
