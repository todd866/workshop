"""Charge the trial to the first settlement. Scale all changes by 115."""
from collections import defaultdict
from fractions import Fraction as Q
from verify_transfer_pivotal import audit, many, improve

rows = []
assert improve(many,115,capture=rows) == (533,188442,2335,115)
groups = defaultdict(list)
audit(rows,lambda i,j,net: groups[i,j].append(-2*net))
assert len(groups)==88 and sum(map(len,groups.values()))==400
plans = []
for outcomes in groups.values():
    g = sum(max(0,x) for x in outcomes)
    l = sum(max(0,-x) for x in outcomes)
    reserve = max(0,-min(outcomes))
    plans.append((g,l,reserve,len(outcomes)))
assert Q(sum(min(g,l) for g,l,_,_ in plans),115*400) == Q(2353,11500)
print("mixed classes",sum(min(g,l)>0 for g,l,_,_ in plans))
print("max trial debit",Q(max(r for _,_,r,_ in plans),115))
print("blind trial-all break-even strictly above",
      Q(sum(l for _,l,_,_ in plans),sum(min(g,l) for g,l,_,_ in plans)))
for h in (1,2,5,10,100):
    blind = sum(h*max(0,g-l) for g,l,_,_ in plans)
    informed = sum(h*g for g,_,_,_ in plans)
    trial = sum(h*g-l for g,l,_,_ in plans)
    print("uses",h,"trial-all gain",Q(trial-blind,46000),
          "advance information gain",Q(informed-blind,46000))
    for capital in (0,1,2,4,5,500):
        for fee in (0,23):  # prepaid per block, in 1/115 units
            gain = eligible = taken = 0
            for g,l,r,n in plans:
                cash = 115*capital
                count = h if r == 0 else min(h,cash//r)
                baseline = count*max(0,g-l)
                assert baseline == max(k*(g-l) for k in range(h+1) if k*r<=cash)
                if cash < r+fee:
                    continue
                eligible += n
                better = h*g-l-n*fee-baseline
                gain += max(0,better)
                if better>0:
                    taken += n
            if capital==500 and fee==0:
                assert max(0,trial-blind) <= gain <= informed-blind
            if h==5 or (capital==500 and fee==0):
                print("cash, fee, eligible, used, value",capital,fee,eligible,taken,Q(gain,46000))
