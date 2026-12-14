"""Emit endpoint multiplicities and the counting coefficients of Sections 7–8."""
import csv
import sys
from check import reps, arithmetic

def main():
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['h','8h-1','8h+1','R_minus','R_plus','sequences_below_at_h',
                     'sequences_above_at_h','D_before','D_at','D_after','attainable'])
    earlier = 0
    for h in range(1,1001):
        m, p = 8*h-1, 8*h+1
        rm, rp = arithmetic(m), arithmetic(p)
        if (rm,rp) != (len(list(reps(m))),len(list(reps(p)))):
            raise ArithmeticError('Enumeration differs at h='+str(h))
        lower, upper = rm, rm+2*rp
        writer.writerow([h,m,p,rm,rp,lower,upper,earlier,earlier+lower,
                        earlier+lower+upper,int(lower+upper>0)])
        earlier += lower+upper
if __name__ == '__main__':
    main()
