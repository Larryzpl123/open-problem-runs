LoadPackage("smallgrp":OnlyNeeded);; LoadPackage("polycyclic":OnlyNeeded);;
# Theorem A: o(x) chi(1) |T meet K : T0 meet K| <= tau_T |C_P(x)|, for every normal T with T0<=T<=A. Also data on tight pairs with tau_A>1.
cnt:=[];; add:=function(k) local a; a:=PositionProperty(cnt,c->c[1]=k); if a=fail then Add(cnt,[k,1]); else cnt[a][2]:=cnt[a][2]+1; fi; end;;
run:=function(q,ids,dl)
 local L,p,id,P,D,chi,K,A,x,T0,I,o,xx,NS,cls,n,bad,eq,T,tau,l,r,tA;
 p:=Factors(q)[1];L:=m->LogInt(NumeratorRat(m),p)-LogInt(DenominatorRat(m),p);n:=0;bad:=0;eq:=0;
 for id in ids do P:=SmallGroup(q,id); if DerivedLength(P)<>dl then continue; fi; D:=DerivedSubgroup(P);
  NS:=Filtered(NormalSubgroups(P),A->IsSubset(A,D)); cls:=List(ConjugacyClasses(P),Representative);
  for chi in Irr(P) do if chi[1]>1 then K:=KernelOfCharacter(chi);
   for A in Filtered(NS,A->Size(A)*chi[1]=q and IsSubset(K,DerivedSubgroup(A)) and IsSubset(A,K)) do
    if Number(Irr(A),l->l[1]=1 and ScalarProduct(RestrictedClassFunction(chi,A),l)>0)<>chi[1] then continue; fi;
    for x in cls do if x in A and Order(x)>1 and x^chi<>0 then xx:=Subgroup(P,[x]);T0:=NormalClosure(P,xx);I:=Size(Intersection(T0,K));o:=Order(x);
     for T in Filtered(NormalSubgroups(P),T->IsSubset(T,T0) and IsSubset(A,T)) do
      tau:=Number(Orbit(T,x),y->y in xx); l:=o*chi[1]*Size(Intersection(T,K))/I; r:=tau*Size(Centralizer(P,x)); n:=n+1;
      if l>r then bad:=bad+1; fi; if l=r and tau>1 then eq:=eq+1; fi;
      if T=A and tau>1 then add([L(Size(Centralizer(P,x))/o/chi[1]),L(Size(K)/I),L(tau),L(r/l)]); fi;
     od; fi; od; od; fi; od; od;
 Print(q," dl",dl," tests ",n," fails ",bad," equality with tau>1 ",eq,"\n"); end;

run(81,[1..15],2);
