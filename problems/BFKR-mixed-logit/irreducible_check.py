"""PARI/GP (via cypari2): W_n is irreducible over Q for 3 <= n <= 800, for even n <= 1022 and for odd n <= 1601.
Total run time about 25 min."""
import sys, os
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _W import W
import cypari2
pari=cypari2.Pari(); pari.allocatemem(12*10**9)
irr=lambda n: pari.polisirreducible(pari('Pol(%s)'%str(W(n)[::-1])))
print('reducible W_n, 3 <= n <= 800:',[n for n in range(3,801) if not irr(n)],flush=True)
print('reducible W_n, even 802 <= n <= 1022:',[n for n in range(802,1023,2) if not irr(n)],flush=True)
print('reducible W_n, odd 801 <= n <= 1601:',[n for n in range(801,1602,2) if not irr(n)],flush=True)
