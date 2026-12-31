# C2 for all metabelian groups of order 3^7: for nonlinear chi with chi(x) <> 0,
# does o(x)*chi(1) divide |C_P(x)|?  Needs GAP with the SmallGrp package.
# To split the work, run with   gap -c "MO:=2; PA:=0;" centralizer_order_3_7.g   (and PA:=1).
LoadPackage("smallgrp", false);;
if not IsBound(MO) then MO := 1; fi;
if not IsBound(PA) then PA := 0; fi;
met := 0;; nfail := 0;; pairs := 0;;
for n in [1..NumberSmallGroups(3^7)] do
  if n mod MO = PA then
    G := SmallGroup(3^7, n);;
    if DerivedLength(G) <= 2 then
      met := met + 1;;
      t := CharacterTable(G);; o := OrdersClassRepresentatives(t);; c := SizesCentralizers(t);;
      for chi in Irr(t) do
        if chi[1] > 1 then
          for i in [1..Length(o)] do
            if chi[i] <> 0 then
              pairs := pairs + 1;;
              if c[i] mod (o[i]*chi[1]) <> 0 then
                nfail := nfail + 1;; Print("FAIL ", n, " ", [chi[1], o[i], c[i], chi[i]], "\n");
              fi;
            fi;
          od;
        fi;
      od;
      Unbind(t);
    fi;
  fi;
od;
Print("part ", PA, " of ", MO, ": metabelian ", met, ", pairs ", pairs, ", failures ", nfail, "\n");
QUIT;
