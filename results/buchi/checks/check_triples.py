from itertools import combinations
from fractions import Fraction
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
print('triples-1',datetime.now(timezone.utc),sha256(Path(__file__).read_bytes()).hexdigest())
rows = [(n*n,n,1) for n in range(27)]
tests=0
for i,j,k in combinations(range(27),3):
    for A,B,C in [(1,0,0),(0,1,0)]+rows:
        def coef(x,y,z):
            return Fraction(A-(y+z)*B+y*z*C,(x-y)*(x-z))
        u,v,w=coef(i,j,k),coef(j,k,i),coef(k,i,j)
        assert tuple(u*rows[i][r]+v*rows[j][r]+w*rows[k][r] for r in range(3))==(A,B,C)
        tests+=1
print('triples-1',datetime.now(timezone.utc),'PASS',tests)
