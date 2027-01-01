# Cell biology

Import [Unification.CellBio](../lean/mathlib/Unification/CellBio.lean) for the
whole section, or follow a link below for a narrower dependency. Each constraint
applies to models satisfying the hypotheses in that file.

| Layer | Existing modules | What follows | Next question |
| --- | --- | --- | --- |
| [Fungal partner choice](FUNGI.md#when-communication-groups-matter) | [Assortment](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Under a two-route sampling law, the excess probability of two focal founders equals the within-group sampling probability times variance between groups. | How closely does communication predict realised pairing? |
| [Nuclear clock exchange](FUNGAL_ONTOLOGY.md#what-can-a-pooled-protein-trace-reveal) | [ClockExchange](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | A pooled measurement predicts its successor for every allocation exactly when both compartments retain the same fraction. | Can differences in retention reveal otherwise hidden exchange? |
| [Fungal individuality](FUNGAL_ONTOLOGY.md) | [ReproductiveUnit](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Source groups and sampled pairs give identical total output but can predict opposite lineage changes. | At which level does output depend on composition? |
| [Fungal drift](FUNGI.md#how-often-can-drift-reverse-the-ranks) | [NeutralDrift](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Remaining within-line variation bounds the discrepancy between a large reversal probability and a cross moment. | What determines the effective number of independent descendants? |
| [Shared environments](FUNGI.md#can-a-changing-environment-explain-the-reversals) | [SharedSchedule](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Across a shared schedule of paired selection and switching, every pair of lines has the same rank orientation. | How much variation comes from drift or different encounters? |
| [Fungal rank reversals](FUNGI.md#can-one-frequency-forecast-cover-every-line) | [RankReversal](../lean/mathlib/Unification/CellBio/Fungi/Ranks.lean) | Shared paired-founder dynamics preserve rank. Two published lines reverse order even allowing errors below 14.5 percentage points at both times. | Does the *ham-8* mutation in line 16 account for the reversal? |
| [Snowflake yeast](FUNGI.md#when-do-more-fragments-compensate-for-a-delay) | [ClusterRenewal](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | After a uniform one-step delay, the viable recruitment multiplier must exceed the old growth factor to improve growth. | How do fragment size and age affect recruitment? |
| [Mycelial transport](FUNGI.md#which-way-does-the-cargo-move) | [NetFlow](../lean/mathlib/Unification/CellBio/Fungi/Exchange.lean) | Pooling bins can create apparent counterflow. Sharp load bounds decide when crossing counts certify net transport direction. | Are particle loads known separately in each direction? |
| [Tracked yeast cohorts](FUNGI.md#how-much-can-changing-membership-explain) | [TrackTurnover](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean), [PhaseWitness](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | Track overlap bounds the coherence loss explainable by membership changes. Equal harmonic magnitudes can give different slopes at fixed membership. | How reliable is label continuity when a cell disappears from the record? |
| [Yeast phase forecasts](FUNGI.md#can-the-second-harmonic-predict-the-next-change) | [PhaseDrift](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | The equal-frequency Kuramoto field fixes the instantaneous coherence slope from two oriented harmonics. Across three recordings this direction gives no consistent forecasting advantage over its rotated counterpart. | How much of the change remains once turnover and the imposed medium switches are accounted for? |
| [Budding yeast cell-cycle phases](FUNGI.md#what-a-single-synchrony-score-misses) | [PhaseHarmonics](../lean/mathlib/Unification/CellBio/Fungi/Phases.lean) | The first two phase harmonics determine the mean and variance of pairwise alignment. Published frames can have nearly equal means and different variances. | How much variation is attributable to phase-estimation uncertainty? |
| [Fungal group size](FUNGI.md#can-changing-partners-explain-the-crossing) | [GroupYield](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean), [YieldContrast](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | With complete pairing and fixed type outputs, the yield gap cannot have opposite signs at two compositions, however partners are chosen. A triple response can equal a context-dependent pair response at every frequency. | Which independent observations distinguish group size from environmental effects? |
| [Fungal yield data](FUNGI.md#a-check-against-the-published-yields) | [YieldCurve](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | A fixed pair law constrains all mixed yields to one side of the endpoint chord. Published means cross it. | Which departures from the pair law can account for the shape? |
| Fungal signalling and assortment | [TipCoordination](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean), [PatchShare](../lean/mathlib/Unification/CellBio/Fungi/Assortment.lean) | Separate tip counts miss complementarity. In a linear yield model the variance of patch composition can reverse a lineage gain. | Can communication preferences explain patch variance? |
| [Fungal cooperation](FUNGI.md) | [PairOutput](../lean/mathlib/Unification/CellBio/Fungi/Yield.lean) | With independent pairing and mutual advantage when rare, all mixed starts approach coexistence. Total spore output can fall as one lineage gains share. | How does partner choice change the equilibrium? |
| Chemistry and reaction networks | [Balance](../lean/mathlib/Unification/CellBio/Chemistry/Balance.lean), [kinetic cycle](../lean/mathlib/Unification/CellBio/Motors/KineticCycle.lean), [thermal bounds](../lean/mathlib/Unification/GibbsClausius.lean) | Detailed balance forces cycle closure. A strictly positive state distribution gives nonnegative entropy production. | Which compatible changes also respect irreversible steps? |
| Membranes and transport | [Membrane](../lean/mathlib/NeuroImaging/Bio/Membrane.lean), [cable](../lean/mathlib/NeuroImaging/Bio/Cable.lean), [diffusion](../lean/mathlib/NeuroImaging/Bio/Diffusion.lean), [transport](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [turnover](../lean/mathlib/Unification/ReceiverOnset/Turnover.lean) | A model transfer rate peaks at a specific driving energy. A trained receiver recovers in two steps after one slot is erased. With only one of three slots left, it cannot recover. | How does a pump change the passive equilibrium? |
| Protein folding | [Basin occupancy](../lean/mathlib/Unification/CellBio/Folding/Basin.lean), [delay coverage](../lean/mathlib/Unification/CellBio/Folding/DelayCoverage.lean) | An exact two-state law for every preparation requires equal next-step folded probabilities for states with the same label. | Which additional measurement best separates states with different exit probabilities? |
| Disordered exchange | [DisorderedExchange](../lean/mathlib/Unification/CellBio/Folding/DisorderedExchange.lean) | Partner residence and occupied service can differ. Matching visible transitions preserves responses to finite feedback tests. | Which challenges expose a change in the response? |
| Coordinated coverage | [CoordinatedCoverage](../lean/mathlib/Unification/CellBio/Folding/CoordinatedCoverage.lean) | With exactly uniform proper marginals, excluding the all-false assignment forces the odd parity law. In even populations it is the only such law that never empties either site. In odd populations every such law empties one with probability 2/2^n. | What survives when the marginals are only approximately uniform? |
| Functional identity | [JointRenewal](../lean/mathlib/Unification/CellBio/Folding/JointRenewal.lean) | Preserving the response law and meeting demand under arbitrary switching require both matching visible transitions and a common reserve bound. | Which changes of partner preserve service under load? |
| Continuing turnover | [RenewingIdentity](../lean/mathlib/Unification/CellBio/Folding/RenewingIdentity.lean) | A bounded rank that increases whenever a role keeps its occupant is equivalent to a uniform bound on uninterrupted tenure in supported transitions. | Can every role change hands while response and supply persist? |
| Motors | [All eight modules](../lean/mathlib/Unification/CellBio/Motors.lean) | The energy budget bounds torque and gives a minimum ion count per revolution. | Which measured loads violate the budget? |
| Codes and proofreading | [Copying](../lean/mathlib/Unification/CodesFromCollisions.lean), [proofreading](../lean/mathlib/Unification/RegistrationAssistedTransport.lean), [timing](../lean/mathlib/Unification/CodeTiming.lean), [geometry](../lean/mathlib/Unification/CodeLayerGeometry.lean), [shadow](../lean/mathlib/Unification/CodeShadow.lean) | Repeated discrimination reduces error geometrically in the stated model. A target error places a lower bound on free energy. | What changes with correlated copying errors? |
| Sensing and feedback | [Feedback](../lean/mathlib/Unification/FeedbackBound.lean), [receivers](../lean/mathlib/Unification/ReceiverOnset.lean), [Classical](../lean/mathlib/Unification/Signalling/Classical.lean), [Record](../lean/mathlib/Unification/Signalling/Record.lean), [SelfOpaque](../lean/mathlib/Unification/Signalling/SelfOpaque.lean) | Mutual information bounds the work advantage available from feedback under the finite protocol assumptions. | When can two sensors share that advantage? |
| Regulatory networks | [Population means](../lean/mathlib/Unification/CellBio/Networks/AggregateRecord.lean), [circulation](../lean/mathlib/Unification/CellBio/Networks/Circulation.lean), [message passing](../lean/mathlib/Unification/CellBio/Networks/MessagePassing.lean), [search](../lean/mathlib/Unification/CellBio/Networks/SubnetworkSearch.lean) | Means and omissions recover individuals. The mean alone leaves a full network free for each additional sample. | Test larger searches against exhaustive results. |
| Multicellular life and ageing | [ComplexityProfile](../lean/mathlib/Unification/Multicellular/ComplexityProfile.lean), [Contract](../lean/mathlib/Unification/Multicellular/Contract.lean), [Surveillance](../lean/mathlib/Unification/Multicellular/Surveillance.lean), [Ageing](../lean/mathlib/Unification/Multicellular/Ageing.lean), [HonestLimit](../lean/mathlib/Unification/Multicellular/HonestLimit.lean) | A lagging marker can stay above a threshold after the underlying declining quantity crosses it. | Which paired measurements reveal the decline? |
| [Building memory](ASSOCIATION_STEPS.md) | [AssociationSteps](../lean/mathlib/Unification/Signalling/AssociationSteps.lean) | The best first bit can block the second. A cheaper rival can invade after full learning evolves. | Which environmental changes protect the more flexible reader? |
| [Joint demands](JOINT_QUESTIONS.md) | [JointQuestions](../lean/mathlib/Unification/Signalling/JointQuestions.lean) | Joint success can protect costly memory. Separate credit removes that advantage. | Partial readers can lower the threshold for a new display. What if demonstration order is biased? |
| [Order of examples](DISPLAY_SEQUENCE.md) | [DisplaySequence](../lean/mathlib/Unification/Signalling/DisplaySequence.lean) | Example order can reverse selection. Varying label polarity across encounters can remove that dependence. | Can a population acquire this variation when changing the display costs resources? |
| [Growth across audiences](POLARITY_GROWTH.md) | [PolarityGrowth](../lean/mathlib/Unification/Signalling/PolarityGrowth.lean) | Variation can win across generations while small changes toward it lose. | Can variation arise without a dedicated randomising mechanism? |
| [Using feedback](AUDIENCE_FEEDBACK.md) | [AudienceFeedback](../lean/mathlib/Unification/Signalling/AudienceFeedback.lean) | One context-dependent flag can beat two unlabelled outcomes and free diversity. | Can competition build the flag from simpler observations? |
| [Acquiring a reader](READER_ACQUISITION.md) | [ReaderAcquisition](../lean/mathlib/Unification/Signalling/ReaderAcquisition.lean) | A rule can pay to keep while every first change loses. | Can a separate task fund the inputs before the rule appears? |
| [A shared reserve](SHARED_RESERVE.md) | [SharedReserve](../lean/mathlib/Unification/Signalling/SharedReserve.lean) | Earlier income can open a path through shared equipment. Delayed recruitment can still exhaust the stock. | How often does a second response arrive in time? |
| [Learning two conventions](RESONANT_INPUT.md) | [ResonantInput](../lean/mathlib/Unification/Signalling/ResonantInput.lean) | Three phase labels can fund a pair but leave one input unable to pay alone. | Can the drive itself supply a phase reference? |
| [Relative timing](RELATIVE_INPUT.md) | [RelativeInput](../lean/mathlib/Unification/Signalling/RelativeInput.lean) | Independent delays hide each answer while preserving agreement. Stable relative timing recovers both. | When can contact establish a common timing convention? |
| [Paying for contact](PAID_CONTACT.md) | [PaidContact](../lean/mathlib/Unification/Signalling/PaidContact.lean) | Work paid into one port selects useful relative timing. Keeping the port bit can replace sorting. | How much does it cost to retain the bit? |
| [Resetting a timing record](CONTACT_MEMORY.md) | [ContactMemory](../lean/mathlib/Unification/Signalling/ContactMemory.lean), [ContactHeat](../lean/mathlib/Unification/Signalling/ContactHeat.lean) | Preserving the next port reading lowers the ideal reset debit to the slip entropy. | What excess dissipation can a finite-time reader tolerate? |
| [Imperfect reset](IMPERFECT_RESET.md) | [ImperfectReset](../lean/mathlib/Unification/Signalling/ImperfectReset.lean) | At one slip in 22, four half-swaps pay for the modelled heat and errors where three fail. | Can the margin cover pilot access and control? |
| [Starting a reader](READER_START.md) | [ReaderStart](../lean/mathlib/Unification/Signalling/ReaderStart.lean) | Preparing the bit saves five units. One extra round of the old activity then funds entry for a range of construction prices. | Can the apparatus itself be assembled within that budget? |
| [Reader competition](READER_COMPETITION.md) | [ReaderCompetition](../lean/mathlib/Unification/Signalling/ReaderCompetition.lean) | The simpler activity wins on a common resource. Little overlap can let a costly reader persist at low frequency. | Can access to distinct opportunities arise from the signals themselves? |
| [Finding an empty window](ROUTE_CHOICE.md) | [RouteChoice](../lean/mathlib/Unification/Signalling/RouteChoice.lean) | Two signals permit perfect avoidance. A fixed visit still earns more with equal access. | Can the same signals also unlock use of the resource? |
| [When to visit and what to do](WINDOW_ACTION.md) | [WindowAction](../lean/mathlib/Unification/Signalling/WindowAction.lean) | Changing only a fourth-order arrival correlation reverses which reader earns more. | Can interaction dynamics generate the two arrival laws? |
| [Local phase comparisons](ARRIVAL_CYCLE.md) | [ArrivalCycle](../lean/mathlib/Unification/Signalling/ArrivalCycle.lean) | A loop and short memory generate a reversal invisible in every triple. Cutting the loop removes it. | What selects the link offsets? |
| [Inheritance and shared capture](CYCLE_INHERITANCE.md) | [CycleInheritance](../lean/mathlib/Unification/Signalling/CycleInheritance.lean) | Selection for coverage changes the visitor ranking below a copying-error threshold. Linear returns remove selection. | Can coverage persist when groups exchange members? |
| [Keeping a group together](CYCLE_EXCHANGE.md) | [CycleExchange](../lean/mathlib/Unification/Signalling/CycleExchange.lean) | Partial exchange can destroy coverage even with successful donors. Intact copying repays a bounded cost. | What makes the mode of assembly heritable? |
| [Capture and contact retention](CAPTURE_BOND.md) | [CaptureBond](../lean/mathlib/Unification/Signalling/CaptureBond.lean) | Local capture preserves successful arrangements with equal numbers of successors. Shuffled supply removes the effect. | How much retention does a finite expenditure buy? |
| [Paying for contact maintenance](BOND_BUDGET.md) | [BondBudget](../lean/mathlib/Unification/Signalling/BondBudget.lean) | With fair repair attempts the minimum packet value is 184 with feedback and 715 with fixed allocation. | Can local feedback match the coordinated policy? |
| [Local repair](LOCAL_REPAIR.md) | [LocalRepair](../lean/mathlib/Unification/Signalling/LocalRepair.lean) | One shared assignment lets local stopping match the coordinated threshold. Independent symmetric repair costs more. | Can contact dynamics assign roles without a shared instruction? |
| [Assigning repair roles](PHASE_ROLES.md) | [PhaseRoles](../lean/mathlib/Unification/Signalling/PhaseRoles.lean) | One local phase update assigns a path in odd rings. Roles can settle while phases alternate. | Is the common update tick necessary? |
| [Asynchronous role assignment](ASYNC_ROLES.md) | [AsyncRoles](../lean/mathlib/Unification/Signalling/AsyncRoles.lean) | Sequential local improvement works on four sites. Isolated failures block larger rings even under optimal scheduling. | Can cost-neutral moves remove the obstruction? |
| [Mobile repair roles](NEUTRAL_REPAIR.md) | [NeutralRepair](../lean/mathlib/Unification/Signalling/NeutralRepair.lean) | Directed transport clears all but one mismatch from any odd start. A connected allocation persists while roles rotate. | Can repair finish before roles change? |
| [Repair handoff](REPAIR_HANDOFF.md) | [RepairHandoff](../lean/mathlib/Unification/Signalling/RepairHandoff.lean) | With retained bonds, rotating a role improves reliability but only lowers the packet threshold for short windows or selected seven-round splits. | What if assignments keep moving? |
| [Moving repair roles](ROAMING_REPAIR.md) | [RoamingRepair](../lean/mathlib/Unification/Signalling/RoamingRepair.lean) | All outcome-independent schedules with some rotation lower the real threshold through six rounds and raise it from eight. | Can local feedback avoid the long-window penalty? |
| [Local feedback and collective stopping](LOCAL_GATE.md) | [LocalGate](../lean/mathlib/Unification/Signalling/LocalGate.lean) | A shared stop signal can save attempts without changing connectivity. Its timing affects the minimum affordable window. | Can the group produce this indication within its budget? |
| [Circulating repair permission](REPAIR_TOKEN.md) | [RepairToken](../lean/mathlib/Unification/Signalling/RepairToken.lean) | Three live quota states implement stopping. Terminal loss can defeat the least viable packet at any deadline. | Can a recoverable signal cover its own cost? |
| [Receipt timing](RECEIPT_WINDOW.md) | [ReceiptWindow](../lean/mathlib/Unification/Signalling/ReceiptWindow.lean) | Selective receipts can make repeated delivery affordable. Shared loss can defeat all within-window repetitions at the same marginal error rate. | Can a second path justify its maintenance cost? |
| [Route diversity](ROUTE_DIVERSITY.md) | [RouteDiversity](../lean/mathlib/Unification/Signalling/RouteDiversity.lean) | A four-way failure pattern reverses the return on a second path while every triple and the best mean traffic per transfer agree. | Can groups learn which path to maintain from realised receipts and outcomes? |
| [Entry before equilibrium](ROUTE_ENTRY.md) | [RouteEntry](../lean/mathlib/Unification/Signalling/RouteEntry.lean) | In a class-pooled contest, stronger reproduction can reverse a negative stationary comparison from any starting composition. | What changes when individual repair outcomes affect reproduction directly? |
| [Individual reproduction](INDIVIDUAL_ENTRY.md) | [IndividualEntry](../lean/mathlib/Unification/Signalling/IndividualEntry.lean) | Sharing can reverse entry at matched class means by changing which parents leave descendants. | Can a sharing rule spread when individuals compete inside groups? |
| [Invasion of resource sharing](SHARING_ENTRY.md) | [SharingEntry](../lean/mathlib/Unification/Signalling/SharingEntry.lean) | In the two-route model, opening even a small fraction of the contributor pool can reverse invasion. | Can local exchange and limited dispersal produce sufficiently restricted access? |
| [Sibling dispersal](SIBLING_DISPERSAL.md) | [SiblingDispersal](../lean/mathlib/Unification/Signalling/SiblingDispersal.lean) | Neighbour exchange can protect contributors without recognition. Identical sibling histories remove the advantage. | Can a physical link keep relatives close while preserving distinct exposures? |
| [Self-funded attachment](ATTACHMENT_ENTRY.md) | [AttachmentEntry](../lean/mathlib/Unification/Signalling/AttachmentEntry.lean) | A finite range of tether counts can pay for entry. Rare unattached noncontributors can invade in return when separated individuals rematch. | Does finite partner availability block this reverse invasion? |
| [Finite neighbourhoods](FINITE_REMATCH.md) | [FiniteRematch](../lean/mathlib/Unification/Signalling/FiniteRematch.lean) | Rare unattached rivals can fail to invade if too few local families separate. | Does this protection survive when competition is local too? |
| [Local competition](LOCAL_CONTEST.md) | [LocalContest](../lean/mathlib/Unification/Signalling/LocalContest.lean) | Equal patch output removes protection. Class quotas can delay invasion. | Can resource dynamics generate the quotas? |
| [Resource competition](RESOURCE_WINDOW.md) | [ResourceWindow](../lean/mathlib/Unification/Signalling/ResourceWindow.lean) | Patch and class supplies each yield two invasion thresholds in one example. A common supply preserves the ranking. | Does mutual invasion sustain both types in mixed populations? |
| [Mixed populations](MIXED_PERSISTENCE.md) | [MixedPersistence](../lean/mathlib/Unification/Signalling/MixedPersistence.lean) | Strict mutual invasion keeps both frequencies above a positive floor in this deterministic model. | How fast does a rare type recover compared with random loss? |
| [Finite survival](FINITE_SURVIVAL.md) | [FiniteSurvival](../lean/mathlib/Unification/Signalling/FiniteSurvival.lean) | Under independent replacement, 310 balanced families clear 95% retention over 100 generations. A singleton rarely lasts. | When does retention differ detectably from neutral sampling? |
| [Reading selection](HISTORY_RESOLUTION.md) | [HistoryResolution](../lean/mathlib/Unification/Signalling/HistoryResolution.lean) | Opposite invasion signs can coexist with less than 51.5% classification accuracy over 31,000 offspring draws. | Which intermediate record reveals the change most cheaply? |
| [One-bit transfer](ONE_BIT_TRANSFER.md) | [OneBitTransfer](../lean/mathlib/Unification/Signalling/OneBitTransfer.lean) | Parity wins once. Detecting total failure wins at the 75% fixed-reader threshold. | Can an adaptive reader reach that accuracy earlier? |
| [Acquiring a common reader](SHARED_READER.md) | [SharedReader](../lean/mathlib/Unification/Signalling/SharedReader.lean) | Repeated encounters select the four-failure rule from uniform singleton variation. One transfer leaves both means zero. | Can a short encounter or a costly memory sustain selection? |
| [Encounter duration](READER_DURATION.md) | [ReaderDuration](../lean/mathlib/Unification/Signalling/ReaderDuration.lean) | Lengthening the encounter reverses the highest scoring singleton rule exactly three times. | Which reversals survive imperfect memory? |
| [Memory loss](READER_LOSS.md) | [ReaderLoss](../lean/mathlib/Unification/Signalling/ReaderLoss.lean) | Random clearing shifts all three crossings. Independent final flips weaken the signal without reversing the ranking. | What if the environment changes while the reader remembers? |
| [Environmental switching](SWITCHING_READER.md) | [SwitchingReader](../lean/mathlib/Unification/Signalling/SwitchingReader.lean) | Optimal retention shrinks with switching. Multiword codes can beat every singleton. | Can ordinary changes to a response table reach those codes? |
| [Incremental acquisition](READER_PATHS.md) | [ReaderPaths](../lean/mathlib/Unification/Signalling/ReaderPaths.lean) | A tuned singleton can resist every table edit while losing to a joint change in recognition and retention. | Does environmental drift open a path without a coordinated mutation? |
| [Temporary instability](READER_EXCURSION.md) | [ReaderExcursion](../lean/mathlib/Unification/Signalling/ReaderExcursion.lean) | Retuning during an excursion opens a lasting route to a better table. Frozen retention blocks it. | Can slower adjustment or finite replacement close that route? |
| [Founder loss](READER_FOUNDER.md) | [ReaderFounder](../lean/mathlib/Unification/Signalling/ReaderFounder.lean) | A fresh flag changes the ranking. A lone variant can remain close to neutral fixation odds even while favoured. | Can repeated use or group competition amplify the small advantage? |
| [Group decisions](READER_GROUPS.md) | [ReaderGroups](../lean/mathlib/Unification/Signalling/ReaderGroups.lean) | Pooling can make a costly change pay for each adopter. Saturation can favour a minority of adopters. | Does the advantage survive shared histories and communication costs? |
| [Shared histories](READER_OVERLAP.md) | [ReaderOverlap](../lean/mathlib/Unification/Signalling/ReaderOverlap.lean) | A common environment still allows ten profitable changes. Duplicated observations and message costs lower that number. | Can the common benefit itself emerge under a finite resource budget? |
| [Finite deliveries](READER_SUPPLY.md) | [ReaderSupply](../lean/mathlib/Unification/Signalling/ReaderSupply.lean) | Shared gains arise from useful captures. Surplus allocation can put the incentive to learn in conflict with feeding more members. | Can competing groups acquire pooling from private choices? |
| [From cue to signal](READER_CONSULT.md) | [ReaderConsult](../lean/mathlib/Unification/Signalling/ReaderConsult.lean) | Partial visibility can make listening pay first and active reporting pay second. Full visibility removes the second incentive. | Can exchange itself arise from private choices? |
| [Voluntary exchange](READER_BARTER.md) | [ReaderBarter](../lean/mathlib/Unification/Signalling/ReaderBarter.lean) | Complementary parcel types support trade and signalling. A stable reporting rule can be inaccessible from silence. | What pays for the first exchange opportunity? |
| [Intermittent contact](READER_CONTACT.md) | [ReaderContact](../lean/mathlib/Unification/Signalling/ReaderContact.lean) | Trade can pay for reliable contact before signalling begins. Four ways to divide the opening times sustain one code. | What generates an opening when both sides start closed? |
| [Temporary competition](READER_PULSE.md) | [ReaderPulse](../lean/mathlib/Unification/Signalling/ReaderPulse.lean) | A contested parcel can initiate openings. Trade can sustain them after removal even if signalling was frozen throughout the pulse. | How often do noisy revisions establish and lose the code? |
| [Noisy decisions](READER_NOISE.md) | [ReaderNoise](../lean/mathlib/Unification/Signalling/ReaderNoise.lean) | Reliable contact can persist while the exact code drifts, first to a nearly equivalent rule and eventually towards chance. | Which environments make the rare disagreement consequential? |
| [Coincidence and demand](READER_COINCIDENCE.md) | [ReaderCoincidence](../lean/mathlib/Unification/Signalling/ReaderCoincidence.lean) | Competition for a shared observation reverses the ranking of OR and XOR twice at fixed individual marginals. | Can the advantage survive noisy selection in a changing environment? |
| [A repertoire of rules](READER_REPERTOIRE.md) | [ReaderRepertoire](../lean/mathlib/Unification/Signalling/ReaderRepertoire.lean) | The order of demand regimes can pay for a one-bit choice between two rules. Independent demand removes the premium. | Can finite populations retain this gain under noisy revision? |
| [Collective reuse](READER_REUSE.md) | [ReaderReuse](../lean/mathlib/Unification/Signalling/ReaderReuse.lean) | Paying once saves a bounded cost. Independent contexts stabilise conditional margins while proportional fixation remains near neutral. | What changes when selection acts on realised outcomes? |
| [Predictive defence](DEFENSIVE_ECHO.md) | [DefensiveEcho](../lean/mathlib/Unification/Signalling/DefensiveEcho.lean) | Internal feedback can sustain a corrective waveform after withdrawal. Finite populations eventually lose it. | Can the template and phase relation be acquired? |
| [Learning a corrective waveform](ECHO_LEARNING.md) | [EchoLearning](../lean/mathlib/Unification/Signalling/EchoLearning.lean) | Four exact samples identify one nonzero mode. Stable recruitment can coexist with fading signal. | How does the reader separate overlapping modes? |
| [Resolving two modes](ECHO_RESOLUTION.md) | [EchoResolution](../lean/mathlib/Unification/Signalling/EchoResolution.lean) | Six exact samples detect two distinct modes. Eight suffice for prediction. | When is an extra mode worth its running cost? |
| [Value of extra memory](ECHO_RETURN.md) | [EchoReturn](../lean/mathlib/Unification/Signalling/EchoReturn.lean) | Equal noise variance can reverse the value of retaining a fourth observation. | Can a cheaper context cue replace the longer record? |
| [Compressing an older observation](ECHO_CODE.md) | [EchoCode](../lean/mathlib/Unification/Signalling/EchoCode.lean) | A binary cue retains 99.91% of the extra predictive gain in one channel. Four symbols attain it all. | Can local feedback teach both parties? |
| [Learning through contact](ECHO_CONTACT.md) | [EchoContact](../lean/mathlib/Unification/Signalling/EchoContact.lean) | Success feedback supports local signalling in simulated groups. Opposite conventions can cancel drift. | Can unfamiliar partners learn the orientation cheaply? |
| [Repairing conventions](ECHO_TRANSLATION.md) | [EchoTranslation](../lean/mathlib/Unification/Signalling/EchoTranslation.lean) | Simultaneous reversal preserves disagreement. Independent correction can beat an unaided reader. | When do complementary roles evolve? |
| [Specialisation in repair](ECHO_ROLES.md) | [EchoRoles](../lean/mathlib/Unification/Signalling/EchoRoles.lean) | Repair can benefit both sides jointly yet cost the corrector more than it gains. | Can sharing arise without a prescribed transfer? |
| [Voluntary support](ECHO_SUPPORT.md) | [EchoSupport](../lean/mathlib/Unification/Signalling/EchoSupport.lean) | Evidence about hidden repair can arrive too late for voluntary exchange. | Can correlated observations substitute for independent evidence? |
| [Three-way evidence](ECHO_TRIPLES.md) | [EchoTriples](../lean/mathlib/Unification/Signalling/EchoTriples.lean) | With fixed pair laws five triples can replace 811 independent flags. Pooling loses the benefit. | Can the required dependence emerge from interactions? |
| [Selecting a phase response](ECHO_PHASE.md) | [EchoPhase](../lean/mathlib/Unification/Signalling/EchoPhase.lean) | The best prediction bit needs 31 triples for exchange. A different bit needs 11. | What can pay for preparing a phase reference? |
| [Concentrating a reference](ECHO_REFERENCE.md) | [EchoReference](../lean/mathlib/Unification/Signalling/EchoReference.lean) | Reversible votes concentrate weak agreement. Reuse can spread a common error. | Where do the first agreements come from? |
| [Common phase drive](ECHO_DRIVE.md) | [EchoDrive](../lean/mathlib/Unification/Signalling/EchoDrive.lean) | Shared addresses and local biased inputs give independent phases a common reference. | What sustains the bias supply? |
| [Work to prepare inputs](ECHO_WORK.md) | [EchoWork](../lean/mathlib/Unification/Signalling/EchoWork.lean) | A cap on local polarisation can favour pooling even with abundant work. | Can a finite supply rate reverse the comparison? |
| [Time and memory](ECHO_BUFFER.md) | [EchoBuffer](../lean/mathlib/Unification/Signalling/EchoBuffer.lean) | Serial storage can replace parallel production until readings decay or a deadline intervenes. | What does it cost to keep a reference fresh? |
| [Shared history](ECHO_DRIFT.md) | [EchoDrift](../lean/mathlib/Unification/Signalling/EchoDrift.lean) | Matching individual accuracy can hide a reversal in the best decision. | Can acting on stale evidence change the receiver? |
| [Defence after withdrawal](ECHO_RENEW.md) | [EchoRenew](../lean/mathlib/Unification/Signalling/EchoRenew.lean) | Recruited units can maintain a response after every original defender leaves. | Can repeated contact distinguish individual rigidity from matched exposure? |
| [Repeated partners](ECHO_PARTNER.md) | [EchoPartner](../lean/mathlib/Unification/Signalling/EchoPartner.lean) | Clustering equal exposure helps rare fixed sources and hurts common ones in the tested schedules. | Can a receiver use the timing to choose its contacts? |
| [Timing reinforcement](ECHO_SCHEDULE.md) | [EchoSchedule](../lean/mathlib/Unification/Signalling/EchoSchedule.lean) | A count threshold can guide scarce votes, but two extra reads can buy a better fixed schedule. | Can local interactions supply the decision bit cheaply? |
| [Voting on demand](ECHO_TRIGGER.md) | [EchoTrigger](../lean/mathlib/Unification/Signalling/EchoTrigger.lean) | Testing the first read against a stored reference can outperform full counts observed before sampling. | Can the population maintain its own reference? |
| [Acquiring the reference](ECHO_SEED.md) | [EchoSeed](../lean/mathlib/Unification/Signalling/EchoSeed.lean) | Stored population samples can guide reinforcement. Rapid forgetting undermines confirmation. | Can the benefit pay for maintaining the memory? |
| [Memory upkeep](ECHO_UPKEEP.md) | [EchoUpkeep](../lean/mathlib/Unification/Signalling/EchoUpkeep.lean) | A short reservation can pay across all starts for continuous protection. Recovery has no common winner in this family. | What physical cost and reliability does a register have? |
| [Memory exchange](ECHO_COLLISION.md) | [EchoCollision](../lean/mathlib/Unification/Signalling/EchoCollision.lean) | Reporting a swap can help even without recovering the phase. Compulsory restart can hurt. | How costly is a reliable warning? |
| [Detecting a change](ECHO_WARNING.md) | [EchoWarning](../lean/mathlib/Unification/Signalling/EchoWarning.lean) | A protected tag can detect changes without reading the exchange control. | Can the tag itself tolerate correlated damage? |
| [Shared damage](ECHO_COMMON.md) | [EchoCommon](../lean/mathlib/Unification/Signalling/EchoCommon.lean) | Identical pair laws can reverse the best response to disagreement. | Can a receiver learn the joint disturbance without observing the original? |
| [Revisiting a source](ECHO_REVISIT.md) | [EchoRevisit](../lean/mathlib/Unification/Signalling/EchoRevisit.lean) | Three reports can guide a later decision while their pair laws agree. | How long must the environment persist to recover training costs? |
| [Retiring a rule](ECHO_EXPIRY.md) | [EchoExpiry](../lean/mathlib/Unification/Signalling/EchoExpiry.lean) | A fresh instruction can help while keeping it until replacement hurts. | Can local turnover replace the explicit timer? |
| [Turnover without a timer](ECHO_TURNOVER.md) | [EchoTurnover](../lean/mathlib/Unification/Signalling/EchoTurnover.lean) | A finite copy count can maximise accuracy before charging for storage. | How does partition at division change the optimum? |
| [Division and inheritance](ECHO_DIVISION.md) | [EchoDivision](../lean/mathlib/Unification/Signalling/EchoDivision.lean) | Spreading a defence can cease to pay before using it does. | What changes if carriers can discard copies? |
| [Recovering a phase](ECHO_REGENERATION.md) | [EchoRegeneration](../lean/mathlib/Unification/Signalling/EchoRegeneration.lean) | Partial loss sets a stricter survival threshold than maintenance alone. | Can a finite recurrent population restore the same reference? |
| [Two exposures](ECHO_SPACING.md) | [EchoSpacing](../lean/mathlib/Unification/Signalling/EchoSpacing.lean) | Spacing selects long-run bias with independent branches. Finite noisy panels forget. | What resource budget sustains a specified memory duration? |
| [Finite retention](ECHO_RETENTION.md) | [EchoRetention](../lean/mathlib/Unification/Signalling/EchoRetention.lean) | Independent redraw allows exponentially long retention. Common resets remove the guarantee. | How much shared noise can a finite population tolerate? |
| [Order of shared noise](ECHO_ORDER.md) | [EchoOrder](../lean/mathlib/Unification/Signalling/EchoOrder.lean) | Matched pair laws allow exponential versus linear memory times. | Which physical sources of collective resets survive local repair? |
| [Local resource contests](ECHO_CONTEST.md) | [EchoContest](../lean/mathlib/Unification/Signalling/EchoContest.lean) | A protected allocation permits collective erasure at matched mean cost. A deadline bounds the risk. | Can the protected allocation emerge from repeated use? |
| [Acquired resource claims](ECHO_CLAIM.md) | [EchoClaim](../lean/mathlib/Unification/Signalling/EchoClaim.lean) | Recruited activity persists and obstructs a later memory under fair competition. | What if the defence must also pay for its own renewal? |
| [Shared write supply](ECHO_SUPPLY.md) | [EchoSupply](../lean/mathlib/Unification/Signalling/EchoSupply.lean) | Sustained interference has a reliability threshold. A temporary shortage can erase memory below it. | Can spacing alone protect against the same number of scarce rounds? |
| [Recovery intervals](ECHO_RECOVERY.md) | [EchoRecovery](../lean/mathlib/Unification/Signalling/EchoRecovery.lean) | Spacing changes memory fate. Supply alone misses the yeast timing peak. | Which observations distinguish retriggering from carry-over? |
| [Paired yeast responses](ECHO_EXCHANGE.md) | [EchoExchange](../lean/mathlib/Unification/Signalling/EchoExchange.lean) | A fixed detection floor can hide declines but cannot create new positive ties under common attenuation. | Can noise or selection account for the full profile shift? |
| [Yeast input timing](ECHO_PHASE_DATA.md) | [EchoPhaseData](../lean/mathlib/Unification/Signalling/EchoPhaseData.lean) | The reporter contrast survives arbitrary reweighting of measured fields and mother/daughter means. | What survives matching the full joint input distribution? |
| [Switching and division](ECHO_SWITCH_RATE.md) | [EchoSwitchRate](../lean/mathlib/Unification/Signalling/EchoSwitchRate.lean) | Regression timing under static rates cannot account for the observed field separation. | Can a transition response predict the other periods? |
| [Adaptation rates](ECHO_ADAPTATION.md) | [EchoAdaptation](../lean/mathlib/Unification/Signalling/EchoAdaptation.lean) | One relaxation time intersects all five chamber ranges in three of five experiments. Two times suffice in the others. | Does a difference persist after return to a common medium? |
| [Opposing responses](ECHO_POLARITY.md) | [EchoPolarity](../lean/mathlib/Unification/Signalling/EchoPolarity.lean) | One glucose series violates a bound for any number of same-direction relaxation modes. | Does the contrast persist under independent sampling? |
| [Response nonlinearity](ECHO_MOMENTS.md) | [EchoMoments](../lean/mathlib/Unification/Signalling/EchoMoments.lean) | One decay with a cubic readout fits all five glucose ranges. Quadratics reduce to the linear case. | Can within-cycle observations distinguish the two fits? |
| [Half-cycle symmetry](ECHO_SYMMETRY.md) | [EchoSymmetry](../lean/mathlib/Unification/Signalling/EchoSymmetry.lean) | Unique symmetric cycles force matching readings. All 13 chambers at 96 minutes show a positive OFF minus ON contrast under four counts. | Can a directional reader explain the timing? |
| [Timing transfer](ECHO_TIMING.md) | [EchoTiming](../lean/mathlib/Unification/Signalling/EchoTiming.lean) | At 192 minutes a quarter of the medium-by-timing interaction helps in both directions under every single chamber omission. | Does a fixed fraction transfer to new data? |
| [A decaying bit](ECHO_LATCH.md) | [EchoLatch](../lean/mathlib/Unification/Signalling/EchoLatch.lean) | Independent copies amplify useful and harmful predictions. Local selection misses some transferable rules. | Can selection across environments improve transfer? |
| [Transfer across periods](ECHO_PORTABILITY.md) | [EchoPortability](../lean/mathlib/Unification/Signalling/EchoPortability.lean) | Mean transfer gains are negative at every held-out period. A common monotone correction fails at 48 minutes. | Which internal dynamics can produce a rebound? |
| [Resource exchange and timing](ECHO_REBOUND.md) | [EchoRebound](../lean/mathlib/Unification/Signalling/EchoRebound.lean) | Reading stock pays when avoided routing losses exceed upkeep. Three states can implement the shared rebound. | Can a finite reserve sustain the reader during losses? |
| [Finite reserves](ECHO_RESERVE.md) | [EchoReserve](../lean/mathlib/Unification/Signalling/EchoReserve.lean) | At minimum safe capacity, reading only when full maximises sustainable reading frequency. | Can the transaction itself supply the feedback at lower cost? |
| [Transaction memory](ECHO_RECEIPT.md) | [EchoReceipt](../lean/mathlib/Unification/Signalling/EchoReceipt.lean) | Two codes tie on average. Only one can guarantee settlement at intermediate balances. | Can repeated exchange select that convention? |
| [Reusing a finite panel](ECHO_RECURRENCE.md) | [EchoRecurrence](../lean/mathlib/Unification/Signalling/EchoRecurrence.lean) | Distinct readers delay rival majorities in four exact finite models. | When does fidelity become a liability after a change? |
| [Changing target](ECHO_SWITCH.md) | [EchoSwitch](../lean/mathlib/Unification/Signalling/EchoSwitch.lean) | Fresh sensing changes the ranking of copying and voting. | Can readers infer when to switch strategies from their own disagreements? |
| [Disagreement and self-assessment](ECHO_DISAGREEMENT.md) | [EchoDisagreement](../lean/mathlib/Unification/Signalling/EchoDisagreement.lean) | Subtracting agreement due to internal consultation recovers expected target accuracy. | How much does shared noise distort this estimate? |
| [Shared noise](ECHO_SHARED_NOISE.md) | [EchoSharedNoise](../lean/mathlib/Unification/Signalling/EchoSharedNoise.lean) | Phase correspondence allows unbiased one-step comparisons under arbitrary dependence at fixed marginals. | How much history is needed when the scores are noisy? |
| [One-bit comparison](ECHO_CONTRAST.md) | [EchoContrast](../lean/mathlib/Unification/Signalling/EchoContrast.lean) | One carry bit preserves a chosen ternary threshold over a binary channel. | Can independent senders coordinate without a common carry? |
| [Private remainders](ECHO_RESIDUAL.md) | [EchoResidual](../lean/mathlib/Unification/Signalling/EchoResidual.lean) | Independent local carries preserve a collective decision with one conditional final exchange. | Can the reader learn the value of asking without target labels? |
| [Learning when to ask](ECHO_AUDIT.md) | [EchoAudit](../lean/mathlib/Unification/Signalling/EchoAudit.lean) | A known source law can price a query from ordinary windows. Shared inputs can reverse the recommendation. | Which recorded moments identify the source grouping? |
| [Hidden source groups](ECHO_HIDDEN_GROUPS.md) | [EchoHiddenGroups](../lean/mathlib/Unification/Signalling/EchoHiddenGroups.lean) | Every smaller group can miss a distinction that changes the value of asking. | Can local interaction create a useful dependence of this kind? |
| [Local phase loop](ECHO_LOOP.md) | [EchoLoop](../lean/mathlib/Unification/Signalling/EchoLoop.lean) | Local comparisons generate a hidden sharing law. The reader can reverse which class spreads. | Can the loop itself form through local changes to wiring? |
| [Evolving contacts](ECHO_REWIRE.md) | [EchoRewire](../lean/mathlib/Unification/Signalling/EchoRewire.lean) | Local moves enrich triangles in simple graphs. Repeated contacts can take a majority when allowed. | Do finite source capacities favour distinct contacts? |
| [Finite source access](ECHO_CAPACITY.md) | [EchoCapacity](../lean/mathlib/Unification/Signalling/EchoCapacity.lean) | At half access, a load ceiling and convex accuracy select a pairwise-independent allocation. | Can finite replenishing stores support that allocation? |
| [Replenishing stores](ECHO_STORES.md) | [EchoStores](../lean/mathlib/Unification/Signalling/EchoStores.lean) | Three units per store suffice for a four-pattern cycle. | Does irregular replenishment preserve the relationship? |
| [Learning before courtship](ECOLOGICAL_ENTRY.md) | [EcologicalEntry](../lean/mathlib/Unification/Signalling/EcologicalEntry.lean) | Resource competition can raise a pre-existing capacity above the threshold for a new display. | Does the threshold survive when families share environmental shocks? |
| [Changing a convention](CONVENTION_ENTRY.md) | [ConventionEntry](../lean/mathlib/Unification/Signalling/ConventionEntry.lean) | Unilateral changes cannot improve a shared parity test. Demonstrations can make a rare alternative pay. | How can flexible candidates spread before the new display is useful? |
| [Display order](DISPLAY_ORDER.md) | [DisplayOrder](../lean/mathlib/Unification/Signalling/DisplayOrder.lean) | Independent errors can favour higher-order displays. A sensitivity price can remove the advantage entirely. | Can incremental changes reach the best rule? |
| [Courtship and transfer](COURTSHIP_TRANSFER.md) | [CourtshipTransfer](../lean/mathlib/Unification/Signalling/CourtshipTransfer.lean) | A novel display test can reward learning a convention. Choosers gain most from testing when both abilities are common. | Can testing and the ability to transfer evolve together? |
| [Silent changes](READER_ACCESS.md) | [ReaderAccess](../lean/mathlib/Unification/CellBio/Origins/ReaderAccess.lean) | Six silent edits can enable a profitable seventh. Strict improvement alone cannot start this path. | How often does neutral variation reach such a reader? |
| [Cost of memory](READER_COST.md) | [ReaderCost](../lean/mathlib/Unification/CellBio/Origins/ReaderCost.lean) | A less accurate counter can earn more. Charging after resource allocation permits a restoring mixture. | Which rules can arise by incremental changes? |
| [Changing conditions](CHANGING_READER.md) | [Changing](../lean/mathlib/Unification/CellBio/Origins/Changing.lean) | One bit still cannot improve majority under symmetric switching. Exact enumeration bounds a class of three-state counters. | Can competition select a faster counter after paying for switches? |
| [Reader memory](READER_MEMORY.md) | [Memory](../lean/mathlib/Unification/CellBio/Origins/Memory.lean) | For two equally likely environments at stationarity, three states can improve a decision that two cannot. | Can the gain repay the cost of the extra state? |
| [Reading three observations](THREE_OBSERVATIONS.md) | [Triple](../lean/mathlib/Unification/CellBio/Origins/Triple.lean) | Identical pair statistics admit opposite decisions. A fourth comparison under the same hidden assignment identifies the law in this family. | How long can the assignment persist when conditions change? |
| Origins | [Wet–dry cycles](../lean/mathlib/Unification/CellBio/Origins/WetDry.lean), [code formation](../lean/mathlib/Unification/CodeOrigin.lean) | Positive carry-over and constant positive yield give strict accumulation from zero. Complete washout resets the stock. | What changes if yield depends on the stock? |
| Neural imaging | [Biological physics](../lean/mathlib/NeuroImaging/Bio.lean) | The diffusion and vascular models relate physiological parameters to measurable signals. | Which parameter changes leave the signal unchanged? |
| Population change | [Selection](../lean/mathlib/Unification/Anthro/Price.lean), [replicator dynamics](../lean/mathlib/Games/Replicator.lean), [cyclic competition](../lean/mathlib/Games/RockPaperScissors.lean) | The change in a mean trait splits into selection and transmission terms. | Can distinct mixtures produce the same trend? |
| Statistics audit | [Blind-spot library](../lean/mathlib/Unification/StatAudit.lean), [registry](../audit/statistics/registry.json), [guide](../audit/statistics/README.md) | Proper-subset marginals miss parity constraints, group means miss individual sign, stationary snapshots miss cycle current and direction, zero product-moment correlation misses parabolic dependence, and proportional likelihoods give different tail p-values under different stopping rules. | Which extra observables or design constraints close each blind spot? |

## What can a population network tell you?

For $N ≥ 2$ networks on the same edges, multiply the mean by $N$ and subtract
$N-1$ times the mean computed without sample $q$. The difference is exactly
sample $q$ on every edge. For normalized weights, both the omitted weight and
the remaining mass must be nonzero to use the weighted formula. With only the
mean, no named sample is determined when there is at least one edge. For $d$
edges the space of compatible real weights has dimension $(N-1)d$.
Squaring the means before reconstruction can change the answer. For two samples with edge
values $x,y$, the estimate minus the omitted sample’s square is $-(x-y)^2/2$.

## Can snapshots reveal the direction of a cycle?

A three-state ring with clockwise rate two and counterclockwise rate one
spends a third of its time in each state at stationarity. Swapping the rates
leaves that distribution unchanged and reverses the current from $1/3$ to
$-1/3$. Even perfect knowledge of all simultaneous state frequencies cannot
distinguish the two. The proof rules out even a universally correct sign prediction from occupancy alone.

## When can iteration stop?

For a finite nonempty edge set with fixed evidence, sum the absolute values of
the incoming coefficients for each edge. If every sum is at most $k < 1$,
all initial scores converge to the same fixed point. Divide the largest
absolute change in the last update by $1-k$ to bound the previous estimate’s
largest error relative to that fixed point. This measures numerical accuracy
without establishing that the inferred interactions are real.

## Which subnetwork wins?

For a small edge pool, specify a feasibility test and an edge budget $B$.
Exhaustive search returns every feasible subset tied for the highest sum of
edge scores. An empty result means no subset passed the constraints.
If each score can change by at most $ε$, a lead greater than $2Bε$ over
every competitor guarantees the same unique winner. The stopping bound above
can supply $ε$ when the scores come from message passing.

## Can reactions explain a measured change?

Subtract net exchange with the surroundings from the change in amounts.
The remainder is a real linear combination of reaction vectors exactly
when every conserved linear total agrees. For a measured total, compare
the absolute discrepancy with the sum of the error bounds on the initial,
final and exchanged amounts. A larger discrepancy rules out the proposed
balance. Agreement alone does not guarantee a feasible reaction sequence.

## Does material accumulate across wet–dry cycles?

Suppose each wet phase retains a fraction $ρ$ of the old stock and each dry
phase adds a fixed positive amount $b$. Starting from zero, complete washout
leaves exactly $b$ after every cycle. For $0 < ρ < 1$ the stock rises toward
$b/(1-ρ)$. With full retention it grows by $b$ per cycle. For a total
conserved by the reactions, the added amount must come from net exchange.
These assumptions do not establish that a particular chemical system has
positive yield or retention.

## What attracts during folding?

Choose a set of conformations to call folded and fix the observation interval.
If every outside state enters with probability $a$ and every inside state
exits with probability $b$, folded occupancy approaches $a/(a+b)$ whenever
$0 < a+b < 2$. The deviation is multiplied by $1-a-b$ each step. For example, entry and exit probabilities of $3/8$ and $1/8$ give the same
limiting fraction as $3/16$ and $1/16$. The first pair halves the deviation
at each step. The second retains three quarters of it. The worked example
uses the first pair and allows any finite deterministic hidden dynamics.
One hidden bit can alternate forever.

There is a test for the two-state description. If two individual states with the
same label differ by $d$ in their probability of being folded one step later,
any prediction from that label alone misses by at least $d/2$ for one of
them. This is the finite [lumpability condition](https://people.nmsu.edu/jtian/publications/2006-3.pdf)
applied to a chosen basin. Compare [transition path analysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC1100744/)
and [single-molecule tests of a reduced coordinate](https://www.nature.com/articles/nphys3677).
These results do not select a native structure or establish a mechanism for a particular protein.

## How much can a delay trace recover?

Even perfect knowledge of the entire folded fraction over time cannot
distinguish the hidden updates in the example. That observable fails to
separate the underlying states. The [classical delay theorem](https://www.math.ucdavis.edu/~saito/data/synchrosqueezing/takens_detect-strange-attractors-turbulence.pdf)
concerns generic measurements of smooth deterministic dynamics.

Coverage poses a second problem. A trace with $T$ readings, $m+1$ readings
per window and lag $L$ supplies at most $T-mL$ complete windows when one
window fits. If one decoded point per window must cover a $d$-dimensional
closed sup-norm ball of radius $r>0$ to within $ε/2$ for $ε>0$, the trace needs at least
$mL+(⌊r/ε⌋+1)^d$ readings. The grid term grows exponentially in $d$ when $r ≥ ε$.
It makes no assumption about independence or mixing. The relevant dimension
belongs to the region to be covered. Counting atomic coordinates alone
cannot establish it.

## Thesis

A measurement is a record of a larger state. The [finite measurement
limit](../lean/mathlib/Unification/Multicellular/HonestLimit.lean) gives one
precise case. When there are fewer possible readings than states, some states
share a reading. Applying that interpretation to a particular tissue requires
a choice of states and a measurement map.

## Related work elsewhere

This scope check compares the stated results and available module lists. None
of these projects is a dependency.

- [Reaction network theory](https://github.com/akutuva21/crnt-lean) studies how reaction structure constrains dynamics. [Chemistry foundations](https://github.com/FormalChem/FormalChem) includes stoichiometry and detailed balance. Both are relevant to conservation laws.
- [Computing with reaction networks](https://arxiv.org/abs/2607.13531) treats computation and population protocols, including limits of stochastic dynamics.
- [Quartet identifiability](https://github.com/vltanh/lean4-allman2023) and [quartet reconstruction](https://github.com/formal-phylogenetics/lean4-tob-qmc) concern tree structure inferred from gene topologies. The observations here are edge weights averaged across samples.
