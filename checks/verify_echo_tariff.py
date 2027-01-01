"""A payment-blind cue in the shared gate game."""
from verify_echo_relocation import relocate, errors, Q
from verify_echo_sponsor import game
from itertools import product

price = 900000000
fee = 10**9
blind = game(price)
masks = ((6,5,5,0),(11,0,0,5))
rules = list(product((0,1),repeat=2))


def gaps():
    old,_ = relocate(0,0)
    for mask in range(4):
        v = [old[i^mask] for i in range(8)]
        yield (errors(v,3)-errors(v,2))*2**43


def audit(q, shuffle=False):
    delta = list(gaps())
    assert delta == [7086773196,-4613032908,-4613032908,-14809889844]
    gains = []
    for wide,law in enumerate(masks):
        assert sum(law)==16 and law[1]+law[3]==5
        def saving(rule):
            out = Q(0)
            for i,n in enumerate(law):
                seen = Q(5,16) if shuffle else i%2
                seen = q+(1-2*q)*seen
                out += n*delta[i]*((1-seen)*rule[0]+seen*rule[1])/16
            return out-fee*(rule[0]!=rule[1])
        row = {rule:saving(rule) for rule in rules}
        assert row[1,1] == blind[1][2*wide]-blind[0][2*wide]
        if shuffle:
            assert max(row,key=row.get)==(wide,wide)
        elif q<=Q(2,25):
            assert all(row[1,0]>row[key] for key in rules if key!=(1,0))
        gains.append(row[1,0])
    return gains


if __name__ == "__main__":
    for q in (Q(0),Q(2,25)):
        audit(q,True)
        narrow,wide = audit(q)
        slope = blind[0][2]+wide-narrow
        root = 1-price/slope
        assert 0 < root < 1 and slope < 2**44+blind[0][2]+wide-price
        assert narrow == Q(863868659-10630159794*q,4)
        assert wide == Q(15488626289-38000988594*q,4)
        if not q:
            assert root == Q(31420063,39420063)
        print("flip",float(q),"payer share",float(root))
    edge = Q(863868659,10630159794)
    assert audit(edge)[0]==0 and audit(Q(9,100))[0]<0
    assert blind[3][0]/blind[0][2] < Q(16,100)
