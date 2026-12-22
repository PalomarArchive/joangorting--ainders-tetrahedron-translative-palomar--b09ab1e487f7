module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Tet.CholeskyNat
public import Tet.HermiteFourier
public import Tet.CohnElkies
public import Tet.Kronecker
public import Tet.GramCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tet.WitnessData

Exact integer-scaled even-Hermite and monomial witness data (`SCALE_Q = 2^82 * 3 * 5^14`),
constructing `witnessTerms` for `evalHerm3D` / `evalHerm3DHat`, together with exact `SNat`
evaluators, `IsEvenPoly3 15`, `S₃`-symmetry, and `IsEvenIntPolyL1 15` bounds.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Tet

open scoped BigOperators

/-- Common exact integer scale `2^82 * 3 * 5^14 = 3 * 2^68 * 10^14`. -/
def SCALE_Q : Nat := 88544371553805847756800000000000000

/-- Distinct `S₃`-orbit triples of `(k1, k2, k3)`. -/
def orbitTriples (k1 k2 k3 : Nat) : List (Nat × Nat × Nat) :=
  if Nat.beq k1 k2 then
    if Nat.beq k2 k3 then [(k1, k2, k3)]
    else [(k1, k1, k3), (k1, k3, k1), (k3, k1, k1)]
  else if Nat.beq k2 k3 then
    [(k1, k2, k2), (k2, k1, k2), (k2, k2, k1)]
  else
    [(k1, k2, k3), (k1, k3, k2), (k2, k1, k3), (k2, k3, k1), (k3, k1, k2), (k3, k2, k1)]

/-- 174 exact integer-scaled even-Hermite orbit coefficients `SCALE_Q * c_even_herm_Q / (D_2k1 D_2k2 D_2k3)`. -/
noncomputable def hermOrbitData : List (SNat × Nat × Nat × Nat) :=
[
  (SNat.p 76151020035712059476550420989706240, 0, 0, 0),
  (SNat.p 3754382853609481628369677341442048, 1, 0, 0),
  (SNat.m 21873358075673953647627079426048, 2, 0, 0),
  (SNat.p 141061829087118191916990810423296, 1, 1, 0),
  (SNat.m 14249371520527275766819318976512, 3, 0, 0),
  (SNat.m 10212908847013568981579718459392, 2, 1, 0),
  (SNat.m 40305963363431747988264612003840, 1, 1, 1),
  (SNat.m 328814362988705758904744572928, 4, 0, 0),
  (SNat.m 719055009881634864896974356480, 3, 1, 0),
  (SNat.m 690902050471245133009252483072, 2, 2, 0),
  (SNat.m 5071058879049876368327628554240, 2, 1, 1),
  (SNat.p 2562774148723409437392876544, 5, 0, 0),
  (SNat.m 17996146100397384064012476416, 4, 1, 0),
  (SNat.p 3635001209435035954466029568, 3, 2, 0),
  (SNat.m 102695711420126836244563623936, 3, 1, 1),
  (SNat.m 432859188272769722237048979456, 2, 2, 1),
  (SNat.p 157192113672850817525247488, 6, 0, 0),
  (SNat.m 66429671029420247989870592, 5, 1, 0),
  (SNat.p 515491803562173592581074944, 4, 2, 0),
  (SNat.p 563747021528418987530780672, 4, 1, 1),
  (SNat.p 2055514495025255114325319680, 3, 3, 0),
  (SNat.m 3251553774797474579358351360, 3, 2, 1),
  (SNat.m 22635244998774615525118967808, 2, 2, 2),
  (SNat.m 606566079824978771003648, 7, 0, 0),
  (SNat.p 4390042238129469312335872, 6, 1, 0),
  (SNat.m 3710024693369458901581824, 5, 2, 0),
  (SNat.p 38905996202820714665738240, 5, 1, 1),
  (SNat.p 20713373878376201789831168, 4, 3, 0),
  (SNat.p 98898288704706330759004160, 4, 2, 1),
  (SNat.p 47189165896946089665396736, 3, 3, 1),
  (SNat.m 471252837210527211279351808, 3, 2, 2),
  (SNat.m 43616288520383282023552, 8, 0, 0),
  (SNat.p 140897730609134240839680, 7, 1, 0),
  (SNat.m 56978176272781976352768, 6, 2, 0),
  (SNat.p 398421837333004324864000, 6, 1, 1),
  (SNat.m 627317419672893029337088, 5, 3, 0),
  (SNat.p 677921604009797109694464, 5, 2, 1),
  (SNat.m 1040140564996325117054976, 4, 4, 0),
  (SNat.p 8114751644726392966037504, 4, 3, 1),
  (SNat.p 6330432236351094222225408, 4, 2, 2),
  (SNat.p 23584646572868589578616832, 3, 3, 2),
  (SNat.m 602379925270289708352, 9, 0, 0),
  (SNat.m 2400823193441743292160, 8, 1, 0),
  (SNat.m 1990353337366535567360, 7, 2, 0),
  (SNat.p 36805435396133725552640, 7, 1, 1),
  (SNat.p 6299472347696758812672, 6, 3, 0),
  (SNat.m 94959196713590956204032, 6, 2, 1),
  (SNat.m 57651299392743111561728, 5, 4, 0),
  (SNat.p 12375990205326278041600, 5, 3, 1),
  (SNat.p 286587443730104175558656, 5, 2, 2),
  (SNat.m 90332381587941196505088, 4, 4, 1),
  (SNat.p 1095639709433434742489088, 4, 3, 2),
  (SNat.p 1420496848908201663528960, 3, 3, 3),
  (SNat.p 9420536502639171872, 10, 0, 0),
  (SNat.m 41631318815309111296, 9, 1, 0),
  (SNat.m 116511278070691374976, 8, 2, 0),
  (SNat.m 651287814334683660288, 8, 1, 1),
  (SNat.m 447564130186071375360, 7, 3, 0),
  (SNat.m 298132852381321564160, 7, 2, 1),
  (SNat.p 514671514657144753408, 6, 4, 0),
  (SNat.m 4851018938067296866304, 6, 3, 1),
  (SNat.p 1969439486922560110592, 6, 2, 2),
  (SNat.m 813058145303014816256, 5, 5, 0),
  (SNat.m 7229095967724389994496, 5, 4, 1),
  (SNat.m 3272431456566593765376, 5, 3, 2),
  (SNat.m 3071675659490121154560, 4, 4, 2),
  (SNat.p 13095392292900906237952, 4, 3, 3),
  (SNat.p 95684770253316624, 11, 0, 0),
  (SNat.m 2789019264615936, 10, 1, 0),
  (SNat.m 1058668097347408896, 9, 2, 0),
  (SNat.m 6364219961806737408, 9, 1, 1),
  (SNat.m 9195072053409638720, 8, 3, 0),
  (SNat.m 54681289895359505408, 8, 2, 1),
  (SNat.m 19511742848264150400, 7, 4, 0),
  (SNat.m 68577982533750237184, 7, 3, 1),
  (SNat.m 243413608923822030848, 7, 2, 2),
  (SNat.p 30090722628455701504, 6, 5, 0),
  (SNat.m 69999771300404944896, 6, 4, 1),
  (SNat.m 1064297185980254502912, 6, 3, 2),
  (SNat.m 278182607802532861952, 5, 5, 1),
  (SNat.m 2064042900366681554944, 5, 4, 2),
  (SNat.m 4098139955522121973760, 5, 3, 3),
  (SNat.m 5620010798770769641472, 4, 4, 3),
  (SNat.m 3599958822758760, 12, 0, 0),
  (SNat.m 22008574155617280, 11, 1, 0),
  (SNat.m 56986564663426560, 10, 2, 0),
  (SNat.p 42305920477687808, 10, 1, 1),
  (SNat.p 90400908189590528, 9, 3, 0),
  (SNat.p 150642653081526272, 9, 2, 1),
  (SNat.m 285376851591712608, 8, 4, 0),
  (SNat.m 1360741278948800512, 8, 3, 1),
  (SNat.m 7002373598601191424, 8, 2, 2),
  (SNat.m 391282780291745152, 7, 5, 0),
  (SNat.m 2306212806116135936, 7, 4, 1),
  (SNat.m 12528212968717492224, 7, 3, 2),
  (SNat.p 808154979470612096, 6, 6, 0),
  (SNat.p 3490359941716782080, 6, 5, 1),
  (SNat.m 3526105421251592192, 6, 4, 2),
  (SNat.m 2237346246539100160, 6, 3, 3),
  (SNat.m 18968728321868169216, 5, 5, 2),
  (SNat.p 52559154392476278784, 5, 4, 3),
  (SNat.p 140071789221972123648, 4, 4, 4),
  (SNat.m 79419993505572, 13, 0, 0),
  (SNat.m 646571741868416, 12, 1, 0),
  (SNat.m 2042917111041280, 11, 2, 0),
  (SNat.m 2403058392356864, 11, 1, 1),
  (SNat.p 2113437237283840, 10, 3, 0),
  (SNat.p 6412826726010880, 10, 2, 1),
  (SNat.p 6047980457713024, 9, 4, 0),
  (SNat.p 10890099093676032, 9, 3, 1),
  (SNat.p 11941803697852416, 9, 2, 2),
  (SNat.m 14410778166048976, 8, 5, 0),
  (SNat.m 50145761600977664, 8, 4, 1),
  (SNat.p 51215240106192896, 8, 3, 2),
  (SNat.m 8630845144499456, 7, 6, 0),
  (SNat.p 89909688791920128, 7, 5, 1),
  (SNat.p 238047267466199040, 7, 4, 2),
  (SNat.p 1080217088138682368, 7, 3, 3),
  (SNat.p 226862475084188160, 6, 6, 1),
  (SNat.p 1330415772772626432, 6, 5, 2),
  (SNat.p 3065460101026342912, 6, 4, 3),
  (SNat.p 4100588557671256064, 5, 5, 3),
  (SNat.p 4893268276147261440, 5, 4, 4),
  (SNat.p 133546048618, 14, 0, 0),
  (SNat.m 7301882288256, 13, 1, 0),
  (SNat.m 24028199609792, 12, 2, 0),
  (SNat.m 46038899048960, 12, 1, 1),
  (SNat.p 13621548450304, 11, 3, 0),
  (SNat.m 96228780285952, 11, 2, 1),
  (SNat.p 149300240663808, 10, 4, 0),
  (SNat.p 92823630288896, 10, 3, 1),
  (SNat.p 656418050570240, 10, 2, 2),
  (SNat.m 53461184341120, 9, 5, 0),
  (SNat.m 356734313567232, 9, 4, 1),
  (SNat.p 2355008032665600, 9, 3, 2),
  (SNat.m 235366498627624, 8, 6, 0),
  (SNat.p 2143302507451648, 8, 5, 1),
  (SNat.p 1315126286162944, 8, 4, 2),
  (SNat.p 12587545954832384, 8, 3, 3),
  (SNat.m 24010033234336, 7, 7, 0),
  (SNat.p 1562731512993024, 7, 6, 1),
  (SNat.p 4934886401986560, 7, 5, 2),
  (SNat.m 2838959593430016, 7, 4, 3),
  (SNat.p 5660640468334592, 6, 6, 2),
  (SNat.m 31576029508160512, 6, 5, 3),
  (SNat.m 38553534161025024, 6, 4, 4),
  (SNat.m 102852796911386624, 5, 5, 4),
  (SNat.m 185807019, 15, 0, 0),
  (SNat.p 713070624, 14, 1, 0),
  (SNat.m 194636933664, 13, 2, 0),
  (SNat.m 392681775872, 13, 1, 1),
  (SNat.p 112946081664, 12, 3, 0),
  (SNat.m 801743902208, 12, 2, 1),
  (SNat.p 636769896192, 11, 4, 0),
  (SNat.m 4240391570432, 11, 3, 1),
  (SNat.m 2767796184064, 11, 2, 2),
  (SNat.m 1039734503040, 10, 5, 0),
  (SNat.m 8929551933440, 10, 4, 1),
  (SNat.p 7995581933568, 10, 3, 2),
  (SNat.m 4482790362144, 9, 6, 0),
  (SNat.p 6761593161216, 9, 5, 1),
  (SNat.m 41842665012224, 9, 4, 2),
  (SNat.m 19152273836032, 9, 3, 3),
  (SNat.p 162810513636, 8, 7, 0),
  (SNat.m 20385072143296, 8, 6, 1),
  (SNat.m 124294468238848, 8, 5, 2),
  (SNat.m 415595763439616, 8, 4, 3),
  (SNat.m 95943909506432, 7, 7, 1),
  (SNat.m 502550981735424, 7, 6, 2),
  (SNat.m 1289828881132032, 7, 5, 3),
  (SNat.m 1532832815330304, 7, 4, 4),
  (SNat.m 1710981396044800, 6, 6, 3),
  (SNat.m 3129468262760448, 6, 5, 4),
  (SNat.m 5057180543287296, 5, 5, 5)
]

/-- 174 exact integer-scaled monomial orbit coefficients `SCALE_Q * g_tilde_raw_Q / |orbit|`. -/
noncomputable def monomOrbitData : List (SNat × Nat × Nat × Nat) :=
[
  (SNat.p 58706119828687920983206597440307200, 0, 0, 0),
  (SNat.p 12623146900320127294970217499721728, 1, 0, 0),
  (SNat.p 15080697102856850831471111214989312, 2, 0, 0),
  (SNat.p 19125447046107357526898720544653312, 1, 1, 0),
  (SNat.m 8312859865735882368376895287853056, 3, 0, 0),
  (SNat.m 11933145702138920505009454243119104, 2, 1, 0),
  (SNat.m 63583285538348759173794579030736896, 1, 1, 1),
  (SNat.p 7263952459929848044425064944238592, 4, 0, 0),
  (SNat.p 7659052685579584119868912060858368, 3, 1, 0),
  (SNat.p 20647921611556882718677307588870144, 2, 2, 0),
  (SNat.p 88254614325402313562008786139348992, 2, 1, 1),
  (SNat.m 4969894488262644971794606459977728, 5, 0, 0),
  (SNat.m 2510013176958452492874913614397440, 4, 1, 0),
  (SNat.m 14687457366426698714476129260929024, 3, 2, 0),
  (SNat.m 46263936121226017785300815137734656, 3, 1, 1),
  (SNat.m 124337987787237801881232333770588160, 2, 2, 1),
  (SNat.p 2234055675084611479600867089317888, 6, 0, 0),
  (SNat.p 168439234973358375677094669582336, 5, 1, 0),
  (SNat.p 7478450648179170438342435227566080, 4, 2, 0),
  (SNat.p 18918772492717518378443347670859776, 4, 1, 1),
  (SNat.p 11996885458484927780073662306058240, 3, 3, 0),
  (SNat.p 73106921209077742537349806306623488, 3, 2, 1),
  (SNat.p 167736838950433903810078858813636608, 2, 2, 2),
  (SNat.m 720898300458648369178954149396480, 7, 0, 0),
  (SNat.p 268951741826832541813353362751488, 6, 1, 0),
  (SNat.m 2936531086137711559897084889923584, 5, 2, 0),
  (SNat.m 7054471872804404454939299409821696, 5, 1, 1),
  (SNat.m 6096282807896264122938517249589248, 4, 3, 0),
  (SNat.m 29763157919781088842549027072376832, 4, 2, 1),
  (SNat.m 50831902786008304788271697739382784, 3, 3, 1),
  (SNat.m 99279587448605459055895427145531392, 3, 2, 2),
  (SNat.p 158769975081176006898683368964096, 8, 0, 0),
  (SNat.m 154100039360573158262297589710848, 7, 1, 0),
  (SNat.p 805340616296310953434219934646272, 6, 2, 0),
  (SNat.p 1976575809380359896159687781908480, 6, 1, 1),
  (SNat.p 1946531887743907859844327643545600, 5, 3, 0),
  (SNat.p 9201580690860290633706845289578496, 5, 2, 1),
  (SNat.p 2839809438988775955306978497003520, 4, 4, 0),
  (SNat.p 22500166621527111232860577486340096, 4, 3, 1),
  (SNat.p 36936604854357889995672528982376448, 4, 2, 2),
  (SNat.p 62045544013085007356213506852519936, 3, 3, 2),
  (SNat.m 23458064461886293561348443865088, 9, 0, 0),
  (SNat.p 42060428871072884584877641433088, 8, 1, 0),
  (SNat.m 154650306137459266485767307788288, 7, 2, 0),
  (SNat.m 398245629413264780281814529867776, 7, 1, 1),
  (SNat.m 393058312157944618870187887689728, 6, 3, 0),
  (SNat.m 1883569332855361619868634782367744, 6, 2, 1),
  (SNat.m 758821214532463949534185144713216, 5, 4, 0),
  (SNat.m 6374109297237873976442290566070272, 5, 3, 1),
  (SNat.m 10248100641851562850336706587000832, 5, 2, 2),
  (SNat.m 9806622882091049379816082426036224, 4, 4, 1),
  (SNat.m 23703103829078160509226982462980096, 4, 3, 2),
  (SNat.m 36677087207575490389484364544081920, 3, 3, 3),
  (SNat.p 2293531086798001285416896954368, 10, 0, 0),
  (SNat.m 6891684186073926389804155535360, 9, 1, 0),
  (SNat.p 22206784017920269553356127600640, 8, 2, 0),
  (SNat.p 60143523131588802872968772321280, 8, 1, 1),
  (SNat.p 47722413417619790442370172977152, 7, 3, 0),
  (SNat.p 245399319268842582158137731579904, 7, 2, 1),
  (SNat.p 129193540715256991951348991787008, 6, 4, 0),
  (SNat.p 1055016137972477457010498037874688, 6, 3, 1),
  (SNat.p 1765853797504097932541530422116352, 6, 2, 2),
  (SNat.p 157309348605701582306011114373120, 5, 5, 0),
  (SNat.p 2349476399992288974520359065747456, 5, 4, 1),
  (SNat.p 5772077368122327448225487991603200, 5, 3, 2),
  (SNat.p 8530775383835655324970294601318400, 4, 4, 2),
  (SNat.p 12428241120733319125808040741175296, 4, 3, 3),
  (SNat.m 144002414606302111289420283904, 11, 0, 0),
  (SNat.p 700941900075402968503825727488, 10, 1, 0),
  (SNat.m 2475606808506337067411592708096, 9, 2, 0),
  (SNat.m 6923497717223818913945929908224, 9, 1, 1),
  (SNat.m 3190067802525903343953790369792, 8, 3, 0),
  (SNat.m 22346306621077118160649616097280, 8, 2, 1),
  (SNat.m 14241236535128101285300573044736, 7, 4, 0),
  (SNat.m 100333086187039852768612822548480, 7, 3, 1),
  (SNat.m 169457266723241240748808235646976, 7, 2, 2),
  (SNat.m 20001854195648968120292008263680, 6, 5, 0),
  (SNat.m 295362634157339379281137059758080, 6, 4, 1),
  (SNat.m 788839629450661136985720749031424, 6, 3, 2),
  (SNat.m 462612624064348004715522911371264, 5, 5, 1),
  (SNat.m 1708725085874487986460306157076480, 5, 4, 2),
  (SNat.m 2433480888219197935435592163655680, 5, 3, 3),
  (SNat.m 3530079653825716026759740548710400, 4, 4, 3),
  (SNat.p 5517009109677515174764871680, 12, 0, 0),
  (SNat.m 42885334248381906918884507648, 11, 1, 0),
  (SNat.p 210168767029207442556983443456, 10, 2, 0),
  (SNat.p 577679339034960405338066518016, 10, 1, 1),
  (SNat.p 58165723424802904801326137344, 9, 3, 0),
  (SNat.p 1550093931779601285117105930240, 9, 2, 1),
  (SNat.p 984667045945699515674455441408, 8, 4, 0),
  (SNat.p 6287390385257410026888140685312, 8, 3, 1),
  (SNat.p 9077577539156531697178745241600, 8, 2, 2),
  (SNat.p 1798157707682292173693247291392, 7, 5, 0),
  (SNat.p 18084475508183382671343499608064, 7, 4, 1),
  (SNat.p 53864037212431314920223346262016, 7, 3, 2),
  (SNat.p 1569626359402504780335189852160, 6, 6, 0),
  (SNat.p 46369368308446174078499928670208, 6, 5, 1),
  (SNat.p 176898810063901802035943034585088, 6, 4, 2),
  (SNat.p 259399724571779972021065843998720, 6, 3, 3),
  (SNat.p 265631781923004538758736732225536, 5, 5, 2),
  (SNat.p 524647934355004290037332991541248, 5, 4, 3),
  (SNat.p 756905476275670023416665255968768, 4, 4, 4),
  (SNat.m 118947070773900473974915072, 13, 0, 0),
  (SNat.p 1439306083440545174881566720, 12, 1, 0),
  (SNat.m 12468953456131735919270035456, 11, 2, 0),
  (SNat.m 31706513903704149319701495808, 11, 1, 1),
  (SNat.p 5886728653809536812823085056, 10, 3, 0),
  (SNat.m 76593557430706856443179433984, 10, 2, 1),
  (SNat.m 31623963071184761028639457280, 9, 4, 0),
  (SNat.m 314996284817759294043457585152, 9, 3, 1),
  (SNat.m 289714794971449719336848064512, 9, 2, 2),
  (SNat.m 117410432744745617935998910464, 8, 5, 0),
  (SNat.m 531279914107047816817996201984, 8, 4, 1),
  (SNat.m 1599341202628708397969295015936, 8, 3, 2),
  (SNat.m 85530057988449332361988931584, 7, 6, 0),
  (SNat.m 1993498010641690385557928017920, 7, 5, 1),
  (SNat.m 8469173621888011501275992555520, 7, 4, 2),
  (SNat.m 13636702503324310665922107932672, 7, 3, 3),
  (SNat.m 3838111875129405763778542305280, 6, 6, 1),
  (SNat.m 20142437807352447110354093211648, 6, 5, 2),
  (SNat.m 39068759116996937465578966220800, 6, 4, 3),
  (SNat.m 55862186705316920736824030134272, 5, 5, 3),
  (SNat.m 78292902947147202789264347627520, 5, 4, 4),
  (SNat.p 1285750745252782887927808, 14, 0, 0),
  (SNat.m 20758590083426005079293952, 13, 1, 0),
  (SNat.p 442887297441105048938479616, 12, 2, 0),
  (SNat.p 1004716612314549548144918528, 12, 1, 1),
  (SNat.m 333825010859986552669339648, 11, 3, 0),
  (SNat.p 2228750333857859312254189568, 11, 2, 1),
  (SNat.m 147124517256475259137163264, 10, 4, 0),
  (SNat.p 10801569073951513048950767616, 10, 3, 1),
  (SNat.p 6400938757561211656928755712, 10, 2, 2),
  (SNat.p 4045512597276510219847860224, 9, 5, 0),
  (SNat.p 12886557826298406950838206464, 9, 4, 1),
  (SNat.p 9827190193937527074986131456, 9, 3, 2),
  (SNat.p 5046784684974561062677381120, 8, 6, 0),
  (SNat.p 18720804568088804634866483200, 8, 5, 1),
  (SNat.p 166128980195066988159620349952, 8, 4, 2),
  (SNat.p 285850449165661260976563945472, 8, 3, 3),
  (SNat.p 394631168530546970477985792, 7, 7, 0),
  (SNat.p 131710727198306308452153032704, 7, 6, 1),
  (SNat.p 614834388940728057245133176832, 7, 5, 2),
  (SNat.p 1314256190871424538647002611712, 7, 4, 3),
  (SNat.p 1055173336287440826429196992512, 6, 6, 2),
  (SNat.p 2657618973139375388226486272000, 6, 5, 3),
  (SNat.p 3534825761861934288001277362176, 6, 4, 4),
  (SNat.p 5182979388691173942253638909952, 5, 5, 4),
  (SNat.m 6537503293212677111808, 15, 0, 0),
  (SNat.p 25088942160431617671168, 14, 1, 0),
  (SNat.m 6848178296263487099240448, 13, 2, 0),
  (SNat.m 13816261714783779898261504, 13, 1, 1),
  (SNat.p 3973936963241781334376448, 12, 3, 0),
  (SNat.m 28208855775238407696941056, 12, 2, 1),
  (SNat.p 22404348962586254842527744, 11, 4, 0),
  (SNat.m 149195514816426152688615424, 11, 3, 1),
  (SNat.m 97383170806157118430773248, 11, 2, 2),
  (SNat.m 36582405628556186254049280, 10, 5, 0),
  (SNat.m 314180677812702157031342080, 10, 4, 1),
  (SNat.p 281319529817399333618712576, 10, 3, 2),
  (SNat.m 157724164097904447017975808, 9, 6, 0),
  (SNat.p 237902409697525560049139712, 9, 5, 1),
  (SNat.m 1472207894978441381693882368, 9, 4, 2),
  (SNat.m 673860728994151681306394624, 9, 3, 3),
  (SNat.p 5728385691742880139313152, 8, 7, 0),
  (SNat.m 717235963347410498745270272, 8, 6, 1),
  (SNat.m 4373222819099139086049345536, 8, 5, 2),
  (SNat.m 14622475979401651739019968512, 8, 4, 3),
  (SNat.m 3375726211731529249979367424, 7, 7, 1),
  (SNat.m 17681940734986972403249184768, 7, 6, 2),
  (SNat.m 45381819284671274172624666624, 7, 5, 3),
  (SNat.m 53931760124553323460509564928, 7, 4, 4),
  (SNat.m 60199806075509471239051673600, 6, 6, 3),
  (SNat.m 110108375797154274036192116736, 6, 5, 4),
  (SNat.m 177933721955421787359409078272, 5, 5, 5)
]

/-- Witness term list for `evalHerm3D` / `evalHerm3DHat` in `CohnElkies.lean` (816 terms). -/
noncomputable def witnessTerms : List (ℝ × Nat × Nat × Nat) :=
  hermOrbitData.flatMap fun (c, k1, k2, k3) =>
    (orbitTriples k1 k2 k3).map fun (a, b, k) =>
      (c.toReal / (SCALE_Q : ℝ), a, b, k)

/-! ### Part 1: Real Polynomial Evaluators `P_herm_scaled`, `Q_herm_scaled`, `P_monom_scaled` -/

def evalOrbitHeven (k1 k2 k3 : Nat) (z0 z1 z2 : ℝ) : ℝ :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) =>
    evalHEven a (z0 ^ 2) * evalHEven b (z1 ^ 2) * evalHEven k (z2 ^ 2)).sum

def evalOrbitMonom (k1 k2 k3 : Nat) (z0 z1 z2 : ℝ) : ℝ :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) =>
    (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum

noncomputable def evalHermList (signed : Bool) : List (SNat × Nat × Nat × Nat) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, k1, k2, k3) :: rest, z0, z1, z2 =>
    let sgn : ℝ := if signed && ((k1 + k2 + k3) % 2 == 1) then -1 else 1
    sgn * c.toReal * evalOrbitHeven k1 k2 k3 z0 z1 z2 + evalHermList signed rest z0 z1 z2

noncomputable def evalMonomList : List (SNat × Nat × Nat × Nat) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, k1, k2, k3) :: rest, z0, z1, z2 =>
    c.toReal * evalOrbitMonom k1 k2 k3 z0 z1 z2 + evalMonomList rest z0 z1 z2

noncomputable def P_herm_scaled (z0 z1 z2 : ℝ) : ℝ := evalHermList false hermOrbitData z0 z1 z2
noncomputable def Q_herm_scaled (w0 w1 w2 : ℝ) : ℝ := evalHermList true hermOrbitData w0 w1 w2
noncomputable def P_monom_scaled (z0 z1 z2 : ℝ) : ℝ := evalMonomList monomOrbitData z0 z1 z2

/-! ### Part 2: Link to `evalHerm3D` and `evalHerm3DHat` -/

lemma evalHEven_mul_exp (k : Nat) (x : ℝ) :
    psiR (2 * k) x = evalHEven k ((Real.sqrt Real.pi * x) ^ 2) * Real.exp (-Real.pi * x ^ 2) := by
  unfold psiR
  rw [evalHEven_eq_hermitePhys]
  have harg : Real.sqrt 2 * (Real.sqrt Real.pi * x) = Real.sqrt (2 * Real.pi) * x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [harg]

lemma evalHerm3D_map_orbit (c : SNat) (k1 k2 k3 : Nat) (x : Fin 3 → ℝ) :
    evalHerm3D ((orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
      (c.toReal * evalOrbitHeven k1 k2 k3 (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1)
        (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      evalHerm3D (l.map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
        (c.toReal * (l.map fun (a, b, k) =>
          evalHEven a ((Real.sqrt Real.pi * x 0) ^ 2) *
          evalHEven b ((Real.sqrt Real.pi * x 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * x 2) ^ 2)).sum / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3D]
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      unfold evalHerm3D at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [ih, evalHEven_mul_exp a (x 0), evalHEven_mul_exp b (x 1), evalHEven_mul_exp k (x 2)]

      have hexp : Real.exp (-Real.pi * x 0 ^ 2) * Real.exp (-Real.pi * x 1 ^ 2) *
          Real.exp (-Real.pi * x 2 ^ 2) = Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (c.toReal / (SCALE_Q : ℝ)) *
        (evalHEven a ((Real.sqrt Real.pi * x 0) ^ 2) * evalHEven b ((Real.sqrt Real.pi * x 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * x 2) ^ 2)) * hexp
  exact hgen (orbitTriples k1 k2 k3)

lemma orbitTriples_sum_eq (k1 k2 k3 : Nat) :
    ∀ t ∈ orbitTriples k1 k2 k3, t.1 + t.2.1 + t.2.2 = k1 + k2 + k3 := by
  unfold orbitTriples
  split_ifs with h1 h2 h3
  · intro t ht; simp at ht; subst ht; rfl
  · have h12 : k1 = k2 := Nat.beq_eq.mp h1
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  · have h23 : k2 = k3 := Nat.beq_eq.mp h3
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma neg_one_pow_eq_sgn (n : Nat) :
    ((-1 : ℝ) ^ n) = (if n % 2 == 1 then (-1 : ℝ) else 1) := by
  by_cases h : n % 2 = 1
  · have hb : (n % 2 == 1) = true := by simp [h]
    simp only [hb, ↓reduceIte]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr h)
  · have h0 : n % 2 = 0 := by omega
    have hb : (n % 2 == 1) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.mpr h0)

lemma evalHerm3DHat_map_orbit (c : SNat) (k1 k2 k3 : Nat) (u : Fin 3 → ℝ) :
    evalHerm3DHat ((orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
      ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal *
        evalOrbitHeven k1 k2 k3 (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1)
          (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 = k1 + k2 + k3) →
      evalHerm3DHat (l.map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
        ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal * (l.map fun (a, b, k) =>
          evalHEven a ((Real.sqrt Real.pi * u 0) ^ 2) *
          evalHEven b ((Real.sqrt Real.pi * u 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * u 2) ^ 2)).sum / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
    intro l hl
    induction l with
    | nil => simp [evalHerm3DHat]
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk : a + b + k = k1 + k2 + k3 := hl (a, b, k) (List.mem_cons_self ..)
      unfold evalHerm3DHat at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)), habk, neg_one_pow_eq_sgn,
          evalHEven_mul_exp a (u 0), evalHEven_mul_exp b (u 1), evalHEven_mul_exp k (u 2)]
      have hexp : Real.exp (-Real.pi * u 0 ^ 2) * Real.exp (-Real.pi * u 1 ^ 2) *
          Real.exp (-Real.pi * u 2 ^ 2) = Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal / (SCALE_Q : ℝ)) *
        (evalHEven a ((Real.sqrt Real.pi * u 0) ^ 2) * evalHEven b ((Real.sqrt Real.pi * u 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * u 2) ^ 2)) * hexp
  exact hgen (orbitTriples k1 k2 k3) (orbitTriples_sum_eq k1 k2 k3)

lemma evalHerm3D_append (l1 l2 : List (ℝ × Nat × Nat × Nat)) (x : Fin 3 → ℝ) :
    evalHerm3D (l1 ++ l2) x = evalHerm3D l1 x + evalHerm3D l2 x := by
  unfold evalHerm3D; simp [List.map_append, List.sum_append]

lemma evalHerm3DHat_append (l1 l2 : List (ℝ × Nat × Nat × Nat)) (u : Fin 3 → ℝ) :
    evalHerm3DHat (l1 ++ l2) u = evalHerm3DHat l1 u + evalHerm3DHat l2 u := by
  unfold evalHerm3DHat; simp [List.map_append, List.sum_append]

theorem evalHerm3D_witness_eq (x : Fin 3 → ℝ) :
    evalHerm3D witnessTerms x =
      (P_herm_scaled (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  have hgen : ∀ (l : List (SNat × Nat × Nat × Nat)),
      evalHerm3D (l.flatMap fun (c, k1, k2, k3) =>
          (orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
        (evalHermList false l (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3D, evalHermList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, evalHerm3D_append, evalHermList, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_mul]
      rw [evalHerm3D_map_orbit, ih]
      ring
  exact hgen hermOrbitData

theorem evalHerm3DHat_witness_eq (u : Fin 3 → ℝ) :
    evalHerm3DHat witnessTerms u =
      (Q_herm_scaled (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1) (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
  have hgen : ∀ (l : List (SNat × Nat × Nat × Nat)),
      evalHerm3DHat (l.flatMap fun (c, k1, k2, k3) =>
          (orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
        (evalHermList true l (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1) (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3DHat, evalHermList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, evalHerm3DHat_append, evalHermList, Bool.true_and]
      rw [evalHerm3DHat_map_orbit, ih]
      ring
  exact hgen hermOrbitData

/-! ### Part 3: `S₃`-Symmetry & `IsEvenPoly3 15` & `IsEvenIntPolyL1 15` -/

lemma evalOrbitHeven_swap01 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitHeven k1 k2 k3 y x z = evalOrbitHeven k1 k2 k3 x y z := by
  unfold evalOrbitHeven orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h1; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitHeven_swap12 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitHeven k1 k2 k3 x z y = evalOrbitHeven k1 k2 k3 x y z := by
  unfold evalOrbitHeven orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h2; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_swap01 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 y x z = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h1; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_swap12 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 x z y = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h2; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_abs (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 |x| |y| |z| = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom
  simp only [sq_abs]

lemma evalHermList_swap01 (signed : Bool) : ∀ l x y z,
    evalHermList signed l y x z = evalHermList signed l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalHermList, evalOrbitHeven_swap01, evalHermList_swap01 signed rest]

lemma evalHermList_swap12 (signed : Bool) : ∀ l x y z,
    evalHermList signed l x z y = evalHermList signed l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalHermList, evalOrbitHeven_swap12, evalHermList_swap12 signed rest]

lemma evalMonomList_swap01 : ∀ l x y z, evalMonomList l y x z = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_swap01, evalMonomList_swap01 rest]

lemma evalMonomList_swap12 : ∀ l x y z, evalMonomList l x z y = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_swap12, evalMonomList_swap12 rest]

lemma evalMonomList_abs : ∀ l x y z, evalMonomList l |x| |y| |z| = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_abs, evalMonomList_abs rest]

theorem Q_herm_scaled_swap01 (x y z : ℝ) : Q_herm_scaled y x z = Q_herm_scaled x y z :=
  evalHermList_swap01 true hermOrbitData x y z
theorem Q_herm_scaled_swap12 (x y z : ℝ) : Q_herm_scaled x z y = Q_herm_scaled x y z :=
  evalHermList_swap12 true hermOrbitData x y z
theorem P_herm_scaled_swap01 (x y z : ℝ) : P_herm_scaled y x z = P_herm_scaled x y z :=
  evalHermList_swap01 false hermOrbitData x y z
theorem P_herm_scaled_swap12 (x y z : ℝ) : P_herm_scaled x z y = P_herm_scaled x y z :=
  evalHermList_swap12 false hermOrbitData x y z
theorem P_monom_scaled_swap01 (x y z : ℝ) : P_monom_scaled y x z = P_monom_scaled x y z :=
  evalMonomList_swap01 monomOrbitData x y z
theorem P_monom_scaled_swap12 (x y z : ℝ) : P_monom_scaled x z y = P_monom_scaled x y z :=
  evalMonomList_swap12 monomOrbitData x y z
theorem P_monom_scaled_abs (x y z : ℝ) : P_monom_scaled |x| |y| |z| = P_monom_scaled x y z :=
  evalMonomList_abs monomOrbitData x y z

/-- Degree check `k1 + k2 + k3 ≤ 15` on orbit lists. -/
def checkOrbitDeg15 (l : List (SNat × Nat × Nat × Nat)) : Bool :=
  l.all fun (_, k1, k2, k3) => Nat.ble (Nat.add (Nat.add k1 k2) k3) 15

set_option maxRecDepth 2048 in
private theorem hermOrbit_deg15 : checkOrbitDeg15 hermOrbitData = true := rfl
set_option maxRecDepth 2048 in
private theorem monomOrbit_deg15 : checkOrbitDeg15 monomOrbitData = true := rfl

lemma evalOrbitHeven_evenPoly3 (k1 k2 k3 : Nat) (hd : k1 + k2 + k3 ≤ 15) :
    IsEvenPoly3 15 (evalOrbitHeven k1 k2 k3) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenPoly3 15 (fun x y z => (l.map fun (a, b, k) =>
        evalHEven a (x ^ 2) * evalHEven b (y ^ 2) * evalHEven k (z ^ 2)).sum) := by
    intro l hl
    induction l with
    | nil => simpa using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk := hl (a, b, k) (List.mem_cons_self ..); dsimp only at habk
      have h1 : IsEvenPoly3 15 (fun x y z => evalHEven a (x ^ 2) * evalHEven b (y ^ 2) * evalHEven k (z ^ 2)) :=
        IsEvenPoly3.sep habk ⟨evalHEven a, evalHEven_L1 a, fun _ => rfl⟩
          ⟨evalHEven b, evalHEven_L1 b, fun _ => rfl⟩
          ⟨evalHEven k, evalHEven_L1 k, fun _ => rfl⟩
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

lemma evalOrbitMonom_evenPoly3 (k1 k2 k3 : Nat) (hd : k1 + k2 + k3 ≤ 15) :
    IsEvenPoly3 15 (evalOrbitMonom k1 k2 k3) := by
  have hpowL1 : ∀ a : Nat, IsEvenIntPolyL1 a 1 (fun x => (x ^ 2) ^ a) := by
    intro a
    refine ⟨fun t => t ^ a, ⟨fun i => if i = a then 1 else 0, ?_, ?_⟩, fun _ => rfl⟩
    · rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnm
    · intro t
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnm
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenPoly3 15 (fun x y z => (l.map fun (a, b, k) => (x ^ 2) ^ a * (y ^ 2) ^ b * (z ^ 2) ^ k).sum) := by
    intro l hl
    induction l with
    | nil => simpa using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk := hl (a, b, k) (List.mem_cons_self ..); dsimp only at habk
      have h1 : IsEvenPoly3 15 (fun x y z => (x ^ 2) ^ a * (y ^ 2) ^ b * (z ^ 2) ^ k) :=
        IsEvenPoly3.sep habk (hpowL1 a) (hpowL1 b) (hpowL1 k)
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

theorem Q_herm_scaled_evenPoly3 : IsEvenPoly3 15 Q_herm_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalHermList true l) := by
    intro l hl
    induction l with
    | nil => simpa [evalHermList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitHeven_evenPoly3 k1 k2 k3 hl.1).smul
        ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal)
      have h2 := ih hl.2
      simpa [evalHermList, Bool.true_and, mul_assoc] using h1.add h2
  exact hgen hermOrbitData hermOrbit_deg15

theorem P_herm_scaled_evenPoly3 : IsEvenPoly3 15 P_herm_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalHermList false l) := by
    intro l hl
    induction l with
    | nil => simpa [evalHermList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitHeven_evenPoly3 k1 k2 k3 hl.1).smul c.toReal
      have h2 := ih hl.2
      simpa [evalHermList, Bool.false_and] using h1.add h2
  exact hgen hermOrbitData hermOrbit_deg15

theorem P_monom_scaled_evenPoly3 : IsEvenPoly3 15 P_monom_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalMonomList l) := by
    intro l hl
    induction l with
    | nil => simpa [evalMonomList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitMonom_evenPoly3 k1 k2 k3 hl.1).smul c.toReal
      have h2 := ih hl.2
      simpa [evalMonomList] using h1.add h2
  exact hgen monomOrbitData monomOrbit_deg15

/-- Exact `L¹` bound for `Q_herm_scaled (·) b c` and `P_herm_scaled (·) b c` when `b, c ≤ 7`. -/
def He49Bound (k : Nat) : Nat := L1He k * 49 ^ k

def orbitHeL1 (k1 k2 k3 : Nat) : Nat :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) => L1He a * He49Bound b * He49Bound k).sum

def hermListL1 : List (SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, k1, k2, k3) :: rest => snatAbs c * orbitHeL1 k1 k2 k3 + hermListL1 rest

def Q_L1_BOUND : Nat := 142526138539267657607730468826686880448509813011194390962962432

set_option maxRecDepth 2048 in
private theorem hermListL1_le : Nat.ble (hermListL1 hermOrbitData) Q_L1_BOUND = true := rfl

lemma evalOrbitHeven_evenL1 (k1 k2 k3 b c : Nat) (hd : k1 + k2 + k3 ≤ 15) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 (orbitHeL1 k1 k2 k3) (fun w0 => evalOrbitHeven k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenIntPolyL1 15 ((l.map fun (a, i, j) => L1He a * He49Bound i * He49Bound j).sum)
        (fun w0 => (l.map fun (a, i, j) =>
          evalHEven a (w0 ^ 2) * evalHEven i ((b : ℝ) ^ 2) * evalHEven j ((c : ℝ) ^ 2)).sum) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa using h0, fun _ => by simp⟩
    | cons t rest ih =>
      rcases t with ⟨a, i, j⟩
      have haij := hl (a, i, j) (List.mem_cons_self ..); dsimp only at haij
      rcases (evalHEven_L1 i).eval_int_abs_le (b * b) with ⟨zb, hzbeq, hzbbd⟩
      rcases (evalHEven_L1 j).eval_int_abs_le (c * c) with ⟨zc, hzceq, hzcbd⟩
      have hbm : max (b * b) 1 ≤ 49 := max_le (by nlinarith) (by omega)
      have hcm : max (c * c) 1 ≤ 49 := max_le (by nlinarith) (by omega)
      have hzb49 : zb.natAbs ≤ He49Bound i := le_trans hzbbd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
      have hzc49 : zc.natAbs ≤ He49Bound j := le_trans hzcbd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
      have h1 : IsEvenIntPolyL1 15 (L1He a * He49Bound i * He49Bound j)
          (fun w0 => evalHEven a (w0 ^ 2) * evalHEven i ((b : ℝ) ^ 2) * evalHEven j ((c : ℝ) ^ 2)) := by
        have hm := ((evalHEven_L1 a).smul (zb * zc)).mono (D2 := 15) (M2 := L1He a * He49Bound i * He49Bound j) (by omega) (by
          rw [Int.natAbs_mul]
          calc zb.natAbs * zc.natAbs * L1He a
              = L1He a * zb.natAbs * zc.natAbs := by ring
            _ ≤ L1He a * He49Bound i * He49Bound j :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hzb49) hzc49)
        refine ⟨_, hm, fun w0 => ?_⟩
        dsimp only
        have hsqb : ((b * b : Nat) : ℝ) = (b : ℝ) ^ 2 := by push_cast; ring
        have hsqc : ((c * c : Nat) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
        rw [← hsqb, ← hsqc, hzbeq, hzceq]; push_cast; ring
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

theorem evalHermList_evenL1 (signed : Bool) (b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 Q_L1_BOUND (fun w0 => evalHermList signed hermOrbitData w0 (b : ℝ) (c : ℝ)) := by
  have hgen : ∀ l, checkOrbitDeg15 l = true →
      IsEvenIntPolyL1 15 (hermListL1 l) (fun w0 => evalHermList signed l w0 (b : ℝ) (c : ℝ)) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa [hermListL1] using h0, fun _ => by simp [evalHermList]⟩
    | cons t rest ih =>
      rcases t with ⟨co, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      let sZ : ℤ := if signed && ((k1 + k2 + k3) % 2 == 1) then -1 else 1
      have hsabs : (sZ * co.toInt).natAbs = snatAbs co := by
        rw [Int.natAbs_mul, ← snatAbs_eq_toInt_natAbs]
        dsimp only [sZ]; split_ifs <;> simp
      have h1 := ((evalOrbitHeven_evenL1 k1 k2 k3 b c hl.1 hb hc).smul (sZ * co.toInt)).mono
        (le_refl 15) (by rw [hsabs])
      have h1' : IsEvenIntPolyL1 15 (snatAbs co * orbitHeL1 k1 k2 k3)
          (fun w0 => (if signed && ((k1 + k2 + k3) % 2 == 1) then (-1 : ℝ) else 1) * co.toReal *
            evalOrbitHeven k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
        rcases h1 with ⟨g, hg, hgeq⟩
        refine ⟨g, hg, fun w0 => ?_⟩
        rw [← hgeq w0, SNat.toReal_eq_intCast]
        dsimp only [sZ]; split_ifs <;> simp
      have h2 := ih hl.2
      simpa [evalHermList, hermListL1] using h1'.add h2
  exact (hgen hermOrbitData hermOrbit_deg15).mono (le_refl 15) (Nat.ble_eq.mp hermListL1_le)

def orbitMonomL1 (k1 k2 k3 : Nat) : Nat :=
  ((orbitTriples k1 k2 k3).map fun (_, i, j) => 49 ^ i * 49 ^ j).sum

def monomListL1 : List (SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, k1, k2, k3) :: rest => snatAbs c * orbitMonomL1 k1 k2 k3 + monomListL1 rest

def PM_L1_BOUND : Nat := 36703088759491949999924091153379465579599564525010944

set_option maxRecDepth 2048 in
private theorem monomListL1_le : Nat.ble (monomListL1 monomOrbitData) PM_L1_BOUND = true := rfl

theorem P_monom_scaled_evenL1 (b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 PM_L1_BOUND (fun w0 => P_monom_scaled w0 (b : ℝ) (c : ℝ)) := by
  have hpow : ∀ (a i j : Nat), a ≤ 15 →
      IsEvenIntPolyL1 15 (49 ^ i * 49 ^ j) (fun w0 => (w0 ^ 2) ^ a * ((b : ℝ) ^ 2) ^ i * ((c : ℝ) ^ 2) ^ j) := by
    intro a i j ha
    let coef : ℤ := ((b * b) ^ i * (c * c) ^ j : Nat)
    have hcb : coef.natAbs ≤ 49 ^ i * 49 ^ j := by
      rw [Int.natAbs_natCast]
      have hb2 : b * b ≤ 49 := by nlinarith
      have hc2 : c * c ≤ 49 := by nlinarith
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hb2 i) (Nat.pow_le_pow_left hc2 j)
    refine ⟨fun t => (coef : ℝ) * t ^ a, ?_, fun w0 => ?_⟩
    · refine ⟨fun m => if m = a then coef else 0, ?_, fun t => ?_⟩
      · rw [Finset.sum_eq_single a]
        · simpa using hcb
        · intro m _ hne; simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
      · rw [Finset.sum_eq_single a]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    · dsimp only [coef]
      push_cast; ring
  have horb : ∀ (k1 k2 k3 : Nat), k1 + k2 + k3 ≤ 15 →
      IsEvenIntPolyL1 15 (orbitMonomL1 k1 k2 k3) (fun w0 => evalOrbitMonom k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
    intro k1 k2 k3 hd
    have hgen : ∀ l : List (Nat × Nat × Nat), (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
        IsEvenIntPolyL1 15 ((l.map fun (_, i, j) => 49 ^ i * 49 ^ j).sum)
          (fun w0 => (l.map fun (a, i, j) => (w0 ^ 2) ^ a * ((b : ℝ) ^ 2) ^ i * ((c : ℝ) ^ 2) ^ j).sum) := by
      intro l hl
      induction l with
      | nil =>
        have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
        exact ⟨fun _ => 0, by simpa using h0, fun _ => by simp⟩
      | cons t rest ih =>
        rcases t with ⟨a, i, j⟩
        have haij := hl (a, i, j) (List.mem_cons_self ..); dsimp only at haij
        have h1 := hpow a i j (by omega)
        have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
        simpa [List.map_cons, List.sum_cons] using h1.add h2
    exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)
  have hgen : ∀ l, checkOrbitDeg15 l = true →
      IsEvenIntPolyL1 15 (monomListL1 l) (fun w0 => evalMonomList l w0 (b : ℝ) (c : ℝ)) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa [monomListL1] using h0, fun _ => by simp [evalMonomList]⟩
    | cons t rest ih =>
      rcases t with ⟨co, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := ((horb k1 k2 k3 hl.1).smul co.toInt).mono (le_refl 15) (by rw [← snatAbs_eq_toInt_natAbs])
      have h1' : IsEvenIntPolyL1 15 (snatAbs co * orbitMonomL1 k1 k2 k3)
          (fun w0 => co.toReal * evalOrbitMonom k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
        rcases h1 with ⟨g, hg, hgeq⟩
        exact ⟨g, hg, fun w0 => by rw [← hgeq w0, SNat.toReal_eq_intCast]⟩
      have h2 := ih hl.2
      simpa [evalMonomList, monomListL1] using h1'.add h2
  exact (hgen monomOrbitData monomOrbit_deg15).mono (le_refl 15) (Nat.ble_eq.mp monomListL1_le)

/-! ### Part 4: Pure `SNat` Evaluators for `Q_herm_scaled`, `P_herm_scaled`, `P_monom_scaled` -/

/-- Build `[evalHEven 0 (x^2), ..., evalHEven 15 (x^2)]` in pure `SNat`. -/
def hevenTableGo (t8 : Nat) : Nat → Nat → SNat → SNat → List SNat
  | 0, _, _, _ => []
  | rem + 1, j, hPrev2, hPrev1 =>
    -- evalHEven (j+1) t = (8*t - (8*j + 2)) * hPrev1 - 8*j*(2*j - 1) * hPrev2
    let lin := snatSub t8 (Nat.add (Nat.mul 8 j) 2)
    let c2 := Nat.mul (Nat.mul 8 j) (Nat.sub (Nat.mul 2 j) 1)
    let nxt := snatAdd (snatMul lin hPrev1) (snatNeg (snatScaleN c2 hPrev2))
    nxt :: hevenTableGo t8 rem (Nat.add j 1) hPrev1 nxt

def hevenTable16 (x : Nat) : List SNat :=
  let t8 := Nat.mul 8 (Nat.mul x x)
  let h0 := SNat.p 1
  let h1 := snatSub t8 2
  h0 :: h1 :: hevenTableGo t8 14 1 h0 h1

/-- Build `[1, x^2, (x^2)^2, ..., (x^2)^15]` in pure `SNat`. -/
def sqPowTableGo (x2 : Nat) : Nat → Nat → List SNat
  | 0, _ => []
  | rem + 1, cur => SNat.p cur :: sqPowTableGo x2 rem (Nat.mul cur x2)

def sqPowTable16 (x : Nat) : List SNat :=
  sqPowTableGo (Nat.mul x x) 16 1

def evalOrbitInt (t0 t1 t2 : List SNat) : List (Nat × Nat × Nat) → SNat → SNat
  | [], acc => acc
  | (a, b, k) :: rest, acc =>
    let va := t0.getD a (SNat.p 0)
    let vb := t1.getD b (SNat.p 0)
    let vk := t2.getD k (SNat.p 0)
    evalOrbitInt t0 t1 t2 rest (snatAdd acc (snatMul (snatMul va vb) vk))

def evalHermListInt (signed : Bool) (t0 t1 t2 : List SNat) :
    List (SNat × Nat × Nat × Nat) → SNat → SNat
  | [], acc => acc
  | (c, k1, k2, k3) :: rest, acc =>
    let orb := evalOrbitInt t0 t1 t2 (orbitTriples k1 k2 k3) (SNat.p 0)
    let term := snatMul c orb
    let term' := if signed && ((k1 + k2 + k3) % 2 == 1) then snatNeg term else term
    evalHermListInt signed t0 t1 t2 rest (snatAdd acc term')

noncomputable def evalQHInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt true (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) hermOrbitData (SNat.p 0)

noncomputable def evalPHInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt false (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) hermOrbitData (SNat.p 0)

noncomputable def evalPMInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt false (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2) monomOrbitData (SNat.p 0)

lemma hevenTableGo_spec (x : Nat) : ∀ (rem j : Nat) (hPrev2 hPrev1 : SNat),
    hPrev2.toReal = evalHEven (j - 1) ((x : ℝ) ^ 2) →
    hPrev1.toReal = evalHEven j ((x : ℝ) ^ 2) →
    1 ≤ j →
    ∀ m < rem,
      ((hevenTableGo (Nat.mul 8 (Nat.mul x x)) rem j hPrev2 hPrev1).getD m (SNat.p 0)).toReal =
        evalHEven (j + 1 + m) ((x : ℝ) ^ 2)
  | 0, _, _, _, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | rem + 1, j, hPrev2, hPrev1, hp2, hp1, hj, m, hm => by
    let t8 := Nat.mul 8 (Nat.mul x x)
    let lin := snatSub t8 (Nat.add (Nat.mul 8 j) 2)
    let c2 := Nat.mul (Nat.mul 8 j) (Nat.sub (Nat.mul 2 j) 1)
    let nxt := snatAdd (snatMul lin hPrev1) (snatNeg (snatScaleN c2 hPrev2))
    have hnxt : nxt.toReal = evalHEven (j + 1) ((x : ℝ) ^ 2) := by
      have hj1 : j + 1 = (j - 1) + 2 := by omega
      have hjm : (j - 1) + 1 = j := by omega
      rw [hj1]
      simp only [nxt, lin, c2, t8, snatAdd_toReal, snatMul_toReal, snatSub_toReal, snatNeg_toReal,
        snatScaleN_toReal, hp1, hp2, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, evalHEven, hjm]
      have hcast_c2 : ((8 * j * (2 * j - 1) : Nat) : ℝ) = ((8 * j * (2 * j - 1) : Nat) : ℝ) := rfl
      have hcast_lin : ((8 * (x * x) : Nat) : ℝ) = 8 * (x : ℝ) ^ 2 := by push_cast; ring
      rw [hcast_lin]; ring
    cases m with
    | zero => dsimp only [hevenTableGo, List.getD_cons_zero]; exact hnxt
    | succ m' =>
      dsimp only [hevenTableGo, List.getD_cons_succ]
      have h := hevenTableGo_spec x rem (Nat.add j 1) hPrev1 nxt
        (by simpa [Nat.add_eq] using hp1) (by simpa [Nat.add_eq] using hnxt) (by simp [Nat.add_eq]) m' (by omega)
      have heq : Nat.add j 1 + 1 + m' = j + 1 + (m' + 1) := by simp [Nat.add_eq]; omega
      rw [heq] at h
      exact h

lemma hevenTable16_getD (x k : Nat) (hk : k ≤ 15) :
    ((hevenTable16 x).getD k (SNat.p 0)).toReal = evalHEven k ((x : ℝ) ^ 2) := by
  rcases k with _ | _ | k'
  · simp [hevenTable16, SNat.toReal, evalHEven]
  · simp only [hevenTable16, List.getD_cons_succ, List.getD_cons_zero, snatSub_toReal, evalHEven, Nat.mul_eq]
    push_cast; ring
  · simp only [hevenTable16, List.getD_cons_succ]
    have h := hevenTableGo_spec x 14 1 (SNat.p 1) (snatSub (Nat.mul 8 (Nat.mul x x)) 2)
      (by simp [SNat.toReal, evalHEven])
      (by simp only [snatSub_toReal, evalHEven, Nat.mul_eq]; push_cast; ring) (le_refl 1) k' (by omega)
    have heq : 1 + 1 + k' = k' + 2 := by omega
    rw [heq] at h; exact h

lemma sqPowTableGo_spec (x : Nat) : ∀ (rem cur m : Nat), m < rem →
    ((sqPowTableGo (Nat.mul x x) rem cur).getD m (SNat.p 0)).toReal = (cur : ℝ) * ((x : ℝ) ^ 2) ^ m
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | rem + 1, cur, 0, _ => by simp [sqPowTableGo, SNat.toReal]
  | rem + 1, cur, m + 1, hm => by
    simp only [sqPowTableGo, List.getD_cons_succ]
    rw [sqPowTableGo_spec x rem (Nat.mul cur (Nat.mul x x)) m (by omega)]
    simp only [Nat.mul_eq, Nat.cast_mul, pow_succ']; ring

lemma sqPowTable16_getD (x k : Nat) (hk : k ≤ 15) :
    ((sqPowTable16 x).getD k (SNat.p 0)).toReal = ((x : ℝ) ^ 2) ^ k := by
  unfold sqPowTable16
  rw [sqPowTableGo_spec x 16 1 k (by omega)]
  simp

lemma evalOrbitInt_toReal (t0 t1 t2 : List SNat) (f0 f1 f2 : Nat → ℝ)
    (h0 : ∀ a ≤ 15, (t0.getD a (SNat.p 0)).toReal = f0 a)
    (h1 : ∀ b ≤ 15, (t1.getD b (SNat.p 0)).toReal = f1 b)
    (h2 : ∀ k ≤ 15, (t2.getD k (SNat.p 0)).toReal = f2 k) :
    ∀ (l : List (Nat × Nat × Nat)) (acc : SNat),
    (∀ s ∈ l, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15) →
    (evalOrbitInt t0 t1 t2 l acc).toReal =
      acc.toReal + (l.map fun (a, b, k) => f0 a * f1 b * f2 k).sum
  | [], acc, _ => by simp [evalOrbitInt]
  | (a, b, k) :: rest, acc, hbd => by
    have hh := hbd (a, b, k) (List.mem_cons_self ..); dsimp only at hh
    simp only [evalOrbitInt, List.map_cons, List.sum_cons]
    rw [evalOrbitInt_toReal t0 t1 t2 f0 f1 f2 h0 h1 h2 rest _ (fun s hs => hbd s (List.mem_cons_of_mem _ hs))]
    rw [snatAdd_toReal, snatMul_toReal, snatMul_toReal, h0 a hh.1, h1 b hh.2.1, h2 k hh.2.2]
    ring

theorem evalQHInt_toReal (x0 x1 x2 : Nat) :
    (evalQHInt x0 x1 x2).toReal = Q_herm_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt true (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) l acc).toReal =
        acc.toReal + evalHermList true l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalHermList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalHermList, Bool.true_and]
      rw [ih _ hl.2, snatAdd_toReal]
      have horb := evalOrbitInt_toReal (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2)
        (fun a => evalHEven a ((x0 : ℝ) ^ 2)) (fun b => evalHEven b ((x1 : ℝ) ^ 2)) (fun k => evalHEven k ((x2 : ℝ) ^ 2))
        (hevenTable16_getD x0) (hevenTable16_getD x1) (hevenTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      by_cases hp : ((k1 + k2 + k3) % 2 == 1) = true
      · simp only [hp, ↓reduceIte, snatNeg_toReal, snatMul_toReal, horb, evalOrbitHeven]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, snatMul_toReal, horb, evalOrbitHeven]; ring
  have h := hgen hermOrbitData (SNat.p 0) hermOrbit_deg15
  simpa [evalQHInt, Q_herm_scaled, SNat.toReal] using h

theorem evalPHInt_toReal (x0 x1 x2 : Nat) :
    (evalPHInt x0 x1 x2).toReal = P_herm_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt false (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) l acc).toReal =
        acc.toReal + evalHermList false l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalHermList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalHermList, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hl.2, snatAdd_toReal, snatMul_toReal]
      have horb := evalOrbitInt_toReal (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2)
        (fun a => evalHEven a ((x0 : ℝ) ^ 2)) (fun b => evalHEven b ((x1 : ℝ) ^ 2)) (fun k => evalHEven k ((x2 : ℝ) ^ 2))
        (hevenTable16_getD x0) (hevenTable16_getD x1) (hevenTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      rw [horb, evalOrbitHeven]; ring
  have h := hgen hermOrbitData (SNat.p 0) hermOrbit_deg15
  simpa [evalPHInt, P_herm_scaled, SNat.toReal] using h

theorem evalPMInt_toReal (x0 x1 x2 : Nat) :
    (evalPMInt x0 x1 x2).toReal = P_monom_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt false (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2) l acc).toReal =
        acc.toReal + evalMonomList l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalMonomList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalMonomList, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hl.2, snatAdd_toReal, snatMul_toReal]
      have horb := evalOrbitInt_toReal (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2)
        (fun a => ((x0 : ℝ) ^ 2) ^ a) (fun b => ((x1 : ℝ) ^ 2) ^ b) (fun k => ((x2 : ℝ) ^ 2) ^ k)
        (sqPowTable16_getD x0) (sqPowTable16_getD x1) (sqPowTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      rw [horb, evalOrbitMonom]; ring
  have h := hgen monomOrbitData (SNat.p 0) monomOrbit_deg15
  simpa [evalPMInt, P_monom_scaled, SNat.toReal] using h

end Tet
