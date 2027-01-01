# When does a shared count pay?

A packet can be easy to store and hard to release. This helps a working group retain what it has made. It can also keep a smaller loop together so long that it never recruits its neighbours during the group's lifetime.

1. [Formation](KIT_TRAP.md) lets contacts form and break as sites exchange packets. Once a loop forms, its members' counts stay within one. A second packet label makes a spanning loop more common at equilibrium and much slower to find.
2. [Inheritance](KIT_TAG.md) makes the extra label costly. A few specialists can survive selection even as their population share approaches zero.
3. [Lifetime](KIT_HARVEST.md) pays for storage when each group independently stops. In a 48-site example the favoured type changes at least three times as average lifetime increases. No payment rewards synchronisation.

The [earlier model](../carrier-walk/README.md) compared fixed wiring. These models still supply one carrier and access to vacant inlets. Their shared count can decrease. Each page distinguishes the Lean steps, the finite calculations and the written arguments.

For the finite checks use Python 3.11 or later in this directory.

```sh
python3 -B kit_trap.py
python3 -B kit_tag.py
python3 -B kit_harvest.py
python3 -B kit_harvest_race.py
```

For the Lean checks run the following from a Lean 4.36.0 project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set `HERE` to the absolute path of this directory first.

```sh
for file in KitTrap KitTag KitHarvest
do
    lake env lean -j1 -DwarningAsError=true "$HERE/$file.lean" || exit 1
done
```

[How inheritance changes access to a shared count](../carrier-vocabulary/KIT_VOCAB.md) compares all 32,768 local exchange rules in a separate two-carrier model. A reversible change of encoding moves the nearest successful variant from eight edits away to one.
