# second solver: export each case from f7dual_proof.py as SMT-LIB and decide with cvc5
import sys,z3,cvc5,time,f7dual_proof as p
k=sys.argv[1];s=z3.Solver()
if k=='61': p.case61(s,p.FANO)
else: p.case52(s,p.FANO,set(p.orbits()[int(k)]))
txt='(set-logic QF_LRA)\n'+'\n'.join(l for l in s.to_smt2().splitlines() if not l.startswith('(set-info'))
tm=cvc5.TermManager();S=cvc5.Solver(tm);S.setOption('tlimit-per','160000');P=cvc5.InputParser(S);P.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,txt,'x');sm=P.getSymbolManager();t=time.time();out=''
while True:
    c=P.nextCommand()
    if c.isNull(): break
    out+=c.invoke(S,sm)
print('cvc5',k,out.strip(),'%.0fs'%(time.time()-t),flush=True)
