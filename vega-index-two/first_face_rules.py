from fractions import Fraction as F
from terminal import template

A,E=template()

MASKS=[tuple(j for j in range(12) if j in range(5,10) and j!=5+i
                  or j not in range(5,10) and A[5+i][j] and j!=10) for i in range(1,5)]

def B(x,y):
    return F(sum(x[i]*y[j]+x[j]*y[i] for i,j in E),2)
