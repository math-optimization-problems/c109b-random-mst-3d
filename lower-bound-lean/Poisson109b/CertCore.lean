module


@[expose] public section

namespace Poisson109b

def precBits : Nat := 48
def scaleS : Nat := 281474976710656
def scaleSM1 : Nat := 281474976710655
def halfS : Nat := 140737488355328
def expCut : Nat := 14

def piLo : Nat := 884279719003555
def piHi : Nat := 884279719003556

def ratLo (n d : Nat) : Nat := (n <<< 48) / d
def ratHi (n d : Nat) : Nat := ((n <<< 48) + (d - 1)) / d
def mulLo (a b : Nat) : Nat := (a * b) >>> 48
def mulHi (a b : Nat) : Nat := (scaleSM1 + a * b) >>> 48
def divLo (a k : Nat) : Nat := (a >>> 48) / k
def divHi (a k : Nat) : Nat := (((scaleSM1 + a) >>> 48) + (k - 1)) / k

def cLLo : Nat := mulLo piLo (ratLo 5 12)
def cLHi : Nat := mulHi piHi (ratHi 5 12)
def v1Lo : Nat := mulLo piLo (ratLo 4 3)
def v1Hi : Nat := mulHi piHi (ratHi 4 3)
def c85Lo : Nat := ratLo 8 5
def c35Hi : Nat := ratHi 3 5

def boxDen : Nat := 200
def hBox : Nat := 100
def ycI : Nat := 142
def vol3DNum : Nat := 435950
def vol3DDen : Nat := 8000000
def v4Lo : Nat := ratLo vol3DNum vol3DDen

def rcN : Nat := 39
def rcD : Nat := 50
def rvN : Nat := 4
def rvD : Nat := 5
def r0N : Nat := 43
def r0D : Nat := 50
def r1N : Nat := 103
def r1D : Nat := 50

def K1 : Nat := 64
def K2 : Nat := 8
def K3 : Nat := 24
def NBy : Nat := 48
def N2 : Nat := 96
def Nt : Nat := 40
def N3 : Nat := 20

def sumSpan (val : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, count + 1 => val lo + sumSpan val (lo + 1) count

private theorem sumSpan_succ (val : Nat → Nat) (lo k : Nat) :
    sumSpan val lo (k + 1) = val lo + sumSpan val (lo + 1) k := rfl

theorem sumSpan_sMid (val : Nat → Nat) (lo nL nR nTot : Nat)
    (hn : nL + nR = nTot) :
    sumSpan val lo nTot = sumSpan val lo nL + sumSpan val (lo + nL) nR := by
  subst hn
  induction nL generalizing lo with
  | zero => simp [sumSpan]
  | succ m ih =>
    have hs : m + 1 + nR = (m + nR) + 1 := by omega
    rw [hs, sumSpan_succ, sumSpan_succ]
    have hR' : (lo + 1) + m = lo + (m + 1) := by omega
    rw [ih (lo + 1), hR', Nat.add_assoc]

theorem sumSpan_sMid_eq (val : Nat → Nat) (lo nL nR nTot sL sR sTot : Nat)
    (hn : nL + nR = nTot) (hs : sL + sR = sTot)
    (hL : sumSpan val lo nL = sL) (hR : sumSpan val (lo + nL) nR = sR) :
    sumSpan val lo nTot = sTot := by
  rw [sumSpan_sMid val lo nL nR nTot hn, hL, hR, hs]

def expNegSmallLo (y : Nat) : Nat :=
  let pLo1 := divLo (scaleS * y) 1; let pHi1 := divHi (scaleS * y) 1
  let pLo2 := divLo (pLo1 * y) 2;   let pHi2 := divHi (pHi1 * y) 2
  let pLo3 := divLo (pLo2 * y) 3;   let pHi3 := divHi (pHi2 * y) 3
  let pLo4 := divLo (pLo3 * y) 4;   let pHi4 := divHi (pHi3 * y) 4
  let pLo5 := divLo (pLo4 * y) 5;   let pHi5 := divHi (pHi4 * y) 5
  let pLo6 := divLo (pLo5 * y) 6;   let pHi6 := divHi (pHi5 * y) 6
  let pLo7 := divLo (pLo6 * y) 7;   let pHi7 := divHi (pHi6 * y) 7
  let pLo8 := divLo (pLo7 * y) 8;   let pHi8 := divHi (pHi7 * y) 8
  let pHi9 := divHi (pHi8 * y) 9
  let pos := scaleS + pLo2 + pLo4 + pLo6 + pLo8
  let neg := pHi1 + pHi3 + pHi5 + pHi7 + pHi9
  pos - neg

def expNegSmallHi (y : Nat) : Nat :=
  let pLo1 := divLo (scaleS * y) 1; let pHi1 := divHi (scaleS * y) 1
  let pLo2 := divLo (pLo1 * y) 2;   let pHi2 := divHi (pHi1 * y) 2
  let pLo3 := divLo (pLo2 * y) 3;   let pHi3 := divHi (pHi2 * y) 3
  let pLo4 := divLo (pLo3 * y) 4;   let pHi4 := divHi (pHi3 * y) 4
  let pLo5 := divLo (pLo4 * y) 5;   let pHi5 := divHi (pHi4 * y) 5
  let pLo6 := divLo (pLo5 * y) 6;   let pHi6 := divHi (pHi5 * y) 6
  let pLo7 := divLo (pLo6 * y) 7;   let pHi7 := divHi (pHi6 * y) 7
  let pLo8 := divLo (pLo7 * y) 8;   let pHi8 := divHi (pHi7 * y) 8
  let pLo9 := divLo (pLo8 * y) 9;   let pHi9 := divHi (pHi8 * y) 9
  let pHi10 := divHi (pHi9 * y) 10
  let pos := scaleS + pHi2 + pHi4 + pHi6 + pHi8 + pHi10
  let neg := pLo1 + pLo3 + pLo5 + pLo7 + pLo9
  pos - neg

def expNegLoAux : Nat → Nat → Nat
  | 0, x => expNegSmallLo x
  | fuel + 1, x =>
    if x ≤ halfS then expNegSmallLo x
    else
      match expNegLoAux fuel ((x + 1) >>> 1) with
      | 0 => 0
      | e + 1 => ((e + 1) * (e + 1)) >>> 48

def expNegLo (x : Nat) : Nat :=
  if expCut * scaleS ≤ x then 0 else expNegLoAux 5 x

def expNegHiAux : Nat → Nat → Nat
  | 0, x => expNegSmallHi x
  | fuel + 1, x =>
    if x ≤ halfS then expNegSmallHi x
    else
      match expNegHiAux fuel (x >>> 1) with
      | 0 => 0
      | e + 1 => (scaleSM1 + (e + 1) * (e + 1)) >>> 48

def expNegHi (x : Nat) : Nat := expNegHiAux 5 x


def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def bypassBoxes : List (Nat × Nat × Nat × Nat × Nat) := [
  (88, 94, 108, 119, 2),
  (88, 94, 120, 130, 26),
  (88, 94, 131, 142, 32),
  (88, 94, 142, 153, 32),
  (88, 94, 154, 164, 26),
  (88, 94, 165, 176, 2),
  (82, 88, 95, 110, 6),
  (82, 88, 111, 126, 35),
  (82, 88, 127, 142, 45),
  (82, 88, 142, 157, 45),
  (82, 88, 158, 173, 35),
  (82, 88, 174, 189, 6),
  (75, 82, 97, 113, 35),
  (75, 82, 114, 130, 49),
  (75, 82, 131, 147, 56),
  (75, 82, 148, 164, 52),
  (75, 82, 165, 181, 41),
  (75, 82, 182, 198, 11),
  (69, 75, 107, 122, 56),
  (69, 75, 123, 137, 63),
  (69, 75, 138, 152, 65),
  (69, 75, 153, 167, 61),
  (69, 75, 168, 182, 52),
  (69, 75, 183, 197, 15),
  (63, 69, 116, 129, 67),
  (63, 69, 130, 142, 71),
  (63, 69, 143, 156, 71),
  (63, 69, 157, 169, 67),
  (63, 69, 170, 183, 59),
  (63, 69, 184, 196, 14),
  (57, 63, 124, 135, 75),
  (57, 63, 136, 147, 77),
  (57, 63, 148, 159, 75),
  (57, 63, 160, 171, 72),
  (57, 63, 172, 183, 65),
  (57, 63, 184, 195, 11),
  (50, 57, 133, 142, 81),
  (50, 57, 143, 152, 81),
  (50, 57, 153, 162, 79),
  (50, 57, 163, 173, 76),
  (50, 57, 174, 183, 63),
  (50, 57, 184, 193, 15),
  (44, 50, 139, 147, 86),
  (44, 50, 148, 156, 85),
  (44, 50, 157, 165, 83),
  (44, 50, 166, 174, 80),
  (44, 50, 175, 183, 58),
  (38, 44, 145, 152, 89),
  (38, 44, 153, 159, 88),
  (38, 44, 160, 167, 86),
  (38, 44, 168, 175, 74),
  (38, 44, 176, 182, 55),
  (38, 44, 183, 190, 7),
  (32, 38, 151, 156, 91),
  (32, 38, 157, 162, 90),
  (32, 38, 163, 169, 82),
  (32, 38, 170, 175, 68),
  (32, 38, 176, 181, 51),
  (32, 38, 182, 188, 5),
  (25, 32, 157, 161, 91),
  (25, 32, 162, 165, 84),
  (25, 32, 166, 170, 73),
  (25, 32, 171, 175, 61),
  (25, 32, 176, 180, 44),
  (25, 32, 181, 185, 12),
  (19, 25, 161, 164, 80),
  (19, 25, 165, 168, 72),
  (19, 25, 169, 171, 64),
  (19, 25, 172, 175, 53),
  (19, 25, 176, 179, 37),
  (19, 25, 180, 182, 17),
  (13, 19, 166, 167, 67),
  (13, 19, 168, 170, 59),
  (13, 19, 171, 172, 53),
  (13, 19, 173, 175, 42),
  (13, 19, 176, 177, 33),
  (13, 19, 178, 180, 5),
  (7, 13, 169, 170, 49),
  (7, 13, 172, 173, 37),
  (7, 13, 176, 177, 4)
]

def boxValid (b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let u0 := b.1; let u1 := b.2.1; let y0 := b.2.2.1; let y1 := b.2.2.2.1; let z1 := b.2.2.2.2
  let dYc0 := absDiff y0 ycI; let dYc1 := absDiff y1 ycI
  let dYc := Nat.max (dYc0 * dYc0) (dYc1 * dYc1)
  let dU0 := absDiff hBox u0; let dU1 := absDiff hBox u1
  let dU := Nat.max (dU0 * dU0) (dU1 * dU1)
  decide (u0 < u1) && decide (0 < z1) && decide (z1 ≤ y0) && decide (y0 < y1) &&
  decide (u1 * u1 + dYc + z1 * z1 ≤ hBox * hBox) &&
  decide (dU + y1 * y1 + z1 * z1 ≤ boxDen * boxDen) &&
  decide (boxDen * boxDen ≤ (hBox + u0) * (hBox + u0) + y0 * y0)

def boxesDisj (a b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  decide (b.2.1 ≤ a.1) || decide (a.2.1 ≤ b.1) || decide (a.2.2.2.1 ≤ b.2.2.1) || decide (b.2.2.2.1 ≤ a.2.2.1)

def allPairsDisj : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | b :: rest => rest.all (boxesDisj b) && allPairsDisj rest

def boxVolSum : List (Nat × Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (u0, u1, y0, y1, z1) :: rest => (u1 - u0) * (y1 - y0) * (2 * z1) + boxVolSum rest

theorem bypassBoxes_valid : bypassBoxes.all boxValid = true := by decide +kernel
theorem bypassBoxes_disj : allPairsDisj bypassBoxes = true := by decide +kernel
theorem bypassBoxes_vol : boxVolSum bypassBoxes = vol3DNum := by decide +kernel


theorem side_cond_concave :
    mulHi (3 * cLHi) (ratHi (rcN * rcN * rcN) (rcD * rcD * rcD)) < 2 * scaleS := by
  decide +kernel

theorem side_cond_convex :
    2 * scaleS < mulLo (3 * cLLo) (ratLo (rvN * rvN * rvN) (rvD * rvD * rvD)) := by
  decide +kernel

theorem side_cond_iso_r0 :
    2 * scaleS < mulLo v1Lo (ratLo (r0N * r0N * r0N) (r0D * r0D * r0D)) := by
  decide +kernel


def f1bLo (rn rd : Nat) : Nat :=
  let r3Hi := ratHi (rn * rn * rn) (rd * rd * rd)
  let ex := expNegLo (mulHi cLHi r3Hi)
  mulLo c85Lo ex - c35Hi

def h1Lo : Nat := ratLo rcN (rcD * K1)
def h2N : Nat := rvN * rcD - rcN * rvD
def h2D : Nat := rcD * rvD * K2
def h2Lo : Nat := ratLo h2N h2D
def h3N : Nat := r0N * rvD - rvN * r0D
def h3D : Nat := rvD * r0D * K3
def h3Lo : Nat := ratLo h3N h3D

def base1Panel (i : Nat) : Nat :=
  mulLo h1Lo ((f1bLo (i * rcN) (rcD * K1) + f1bLo ((i + 1) * rcN) (rcD * K1)) >>> 1)

def base2Panel (i : Nat) : Nat :=
  mulLo h2Lo (f1bLo (rcN * rvD * K2 + (i + 1) * h2N) h2D)

def base3Panel (i : Nat) : Nat :=
  mulLo h3Lo (f1bLo (2 * rvN * r0D * K3 + (2 * i + 1) * h3N) (2 * h3D))

def baseTotalLo : Nat := 177405251721210

theorem base1_sum_eq : sumSpan base1Panel 0 K1 = 173421417407199 := by decide +kernel
theorem base2_sum_eq : sumSpan base2Panel 0 K2 = 1331728267814 := by decide +kernel
theorem base3_sum_eq : sumSpan base3Panel 0 K3 = 2652106046197 := by decide +kernel
theorem base_total_eq : 173421417407199 + 1331728267814 + 2652106046197 = baseTotalLo := by decide +kernel


def bypassPanel (i : Nat) : Nat :=
  let ip := i + 1
  let tn := 4 * NBy * (ip * ip * ip - i * i * i) - 3 * (ip * ip * ip * ip - i * i * i * i)
  let wt := mulLo piLo (ratLo (tn * (r0N * r0N * r0N * r0N)) (6 * (NBy * NBy * NBy * NBy) * (r0D * r0D * r0D * r0D)))
  let sbN := ip * r0N; let sbD := r0D * NBy
  let exb := expNegLo (mulHi cLHi (ratHi (sbN * sbN * sbN) (sbD * sbD * sbD)))
  let saN := i * r0N; let saD := r0D * NBy
  let exa := expNegHi (mulLo v4Lo (ratLo (saN * saN * saN) (saD * saD * saD)))
  let ph := scaleS - exa
  let ph2 := mulLo ph ph
  let qa := scaleS - ph2
  let qa2 := mulHi qa qa
  let qa4 := mulHi qa2 qa2
  let gain := scaleS - qa4
  mulLo (mulLo wt exb) gain

def bypassTotalLo : Nat := 28872533275

theorem bypass_sum_eq : sumSpan bypassPanel 0 NBy = bypassTotalLo := by decide +kernel


def v2Hi (tn td : Nat) : Nat :=
  let td2 := td * td
  let td3 := td2 * td
  let num := 16 * td3 + 12 * tn * td2 - tn * tn * tn
  mulHi piHi (ratHi num (12 * td3))

def mkK2Term (i : Nat) : Nat × Nat :=
  let ip := i + 1
  (ratLo (ip * ip * ip - i * i * i) (3 * Nt * Nt * Nt), v2Hi ip Nt)

def mkK2Terms : List (Nat × Nat) := (List.range Nt).map mkK2Term

def k2Table : List (Nat × Nat) := [
  (1466015503, 1201145466907281),
  (10262108525, 1223244400041181),
  (27854294570, 1245329516304472),
  (54242573636, 1267393907261848),
  (89426945725, 1289430664478006),
  (133407410836, 1311432879517639),
  (186183968970, 1333393643945445),
  (247756620125, 1355306049326118),
  (318125364303, 1377163187224354),
  (397290201503, 1398958149204845),
  (485251131725, 1420684026832293),
  (582008154969, 1442333911671387),
  (687561271235, 1463900895286822),
  (801910480524, 1485378069243297),
  (925055782835, 1506758525105508),
  (1056997178168, 1528035354438147),
  (1197734666523, 1549201648805909),
  (1347268247901, 1570250499773492),
  (1505597922301, 1591174998905593),
  (1672723689723, 1611968237766901),
  (1848645550167, 1632623307922116),
  (2033363503633, 1653133300935932),
  (2226877550122, 1673491308373045),
  (2429187689633, 1693690421798148),
  (2640293922166, 1713723732775935),
  (2860196247721, 1733584332871110),
  (3088894666298, 1753265313648358),
  (3326389177898, 1772759766672381),
  (3572679782520, 1792060783507870),
  (3827766480164, 1811161455719525),
  (4091649270830, 1830054874872038),
  (4364328154518, 1848734132530102),
  (4645803131229, 1867192320258417),
  (4936074200962, 1885422529621677),
  (5235141363717, 1903417852184576),
  (5543004619494, 1921171379511811),
  (5859663968294, 1938676203168076),
  (6185119410115, 1955925414718065),
  (6519370944959, 1972912105726478),
  (6862418572825, 1989629367758001)
]

theorem k2Table_eq : k2Table = mkK2Terms := by decide +kernel

def mkK3Pair (i j : Nat) : Nat × Nat :=
  let ip := i + 1; let jp := j + 1
  let w1n := ip * ip * ip - i * i * i
  let w2n := jp * jp * jp - j * j * j
  let sym := if i == j then 1 else 2
  let w12 := ratLo (sym * w1n * w2n) (9 * N3 * N3 * N3 * N3 * N3 * N3)
  let s2 := i * i + j * j
  let n3sq := N3 * N3
  let fac :=
    if i == 0 || j == 0 then ratLo 1 6
    else if n3sq ≤ s2 then
      let cd := 2 * ip * jp
      let cn := Nat.min (s2 - n3sq) cd
      ratLo (2 * cd + cn) (6 * cd)
    else
      let cd := 2 * i * j
      let diff := Nat.min (n3sq - s2) cd
      ratLo (2 * cd - diff) (6 * cd)
  (mulLo w12 fac, v2Hi ip N3 + v2Hi jp N3 - v1Lo)

def mkK3Row (i : Nat) : List (Nat × Nat) :=
  (List.range (N3 - i)).map (fun d => mkK3Pair i (i + d))

def mkK3Terms : List (Nat × Nat) :=
  (List.range N3).flatMap mkK3Row

def k3Chunk0 : List (Nat × Nat) := [
  (81445, 1267449174744290),
  (1140234, 1311598681964957),
  (3094921, 1355637654220748),
  (6026952, 1399510824029227),
  (9936327, 1443162923907954),
  (14823045, 1486538686374496),
  (20687107, 1529582843946406),
  (27528513, 1572240129141256),
  (35347262, 1614455274476601),
  (44143355, 1656173012470010),
  (53916792, 1697338075639041),
  (64667572, 1737895196501257),
  (76395696, 1777789107574219),
  (89101164, 1816964541375490),
  (102783975, 1855366230422634),
  (117444130, 1892938907233211),
  (133081629, 1929627304324786),
  (149696471, 1965376154214920),
  (167288657, 2000130189421174),
  (185858187, 2033834142461110),
  (3990819, 1355748189185624),
  (21664451, 1399787161441415),
  (42188668, 1443660331249894),
  (69554290, 1487312431128621),
  (103761319, 1530688193595163),
  (144809753, 1573732351167073),
  (192699593, 1616389636361923),
  (247430838, 1658604781697268),
  (309003489, 1700322519690677),
  (377417546, 1741487582859708),
  (452673009, 1782044703721924),
  (534769877, 1821938614794886),
  (623708151, 1861114048596157),
  (719487830, 1899515737643301),
  (822108916, 1937088414453878),
  (931571407, 1973776811545453),
  (1047875303, 2009525661435587),
  (1171020606, 2044279696641841),
  (1301007314, 2077983649681777),
  (29401755, 1443826133697206),
  (114512099, 1487699303505685),
  (188790218, 1531351403384412),
  (281637867, 1574727165850954),
  (393055045, 1617771323422864),
  (523041753, 1660428608617714),
  (671597991, 1702643753953059),
  (838723758, 1744361491946468),
  (1024419055, 1785526555115499),
  (1228683882, 1826083675977715),
  (1451518239, 1865977587050677),
  (1692922125, 1905153020851948),
  (1952895541, 1943554709899092),
  (2231438487, 1981127386709669),
  (2528550962, 2017815783801244),
  (2844232967, 2053564633691378),
  (3178484502, 2088318668897632),
  (5436351991, 2122022621937568),
  (111498623, 1531572473314164),
  (367644110, 1575224573192891),
  (548452688, 1618600335659433),
  (765422983, 1661644493231343),
  (1018554993, 1704301778426193),
  (1307848719, 1746516923761538),
  (1633304161, 1788234661754947)
]

def k3Chunk1 : List (Nat × Nat) := [
  (1994921319, 1829399724923978),
  (2392700192, 1869956845786194),
  (2826640781, 1909850756859156),
  (3296743086, 1949026190660427),
  (3803007107, 1987427879707571),
  (4345432843, 2025000556518148),
  (4924020295, 2061688953609723),
  (5538769463, 2097437803499857),
  (8539466404, 2132191838706111),
  (11943834064, 2165895791746047),
  (303057982, 1618876673071618),
  (904205784, 1662252435538160),
  (1261913567, 1705296593110070),
  (1679239314, 1747953878304920),
  (2156183024, 1790169023640265),
  (2692744698, 1831886761633674),
  (3288924337, 1873051824802705),
  (3944721939, 1913608945664921),
  (4660137504, 1953502856737883),
  (5435171034, 1992678290539154),
  (6269822527, 2031079979586298),
  (7164091985, 2068652656396875),
  (8117979406, 2105341053488450),
  (11884358882, 2141089903378584),
  (16157296221, 2175843938584838),
  (20959178922, 2209547891624774),
  (674448576, 1705628198004702),
  (1882526797, 1748672355576612),
  (2505094714, 1791329640771462),
  (3216600905, 1833544786106807),
  (4017045370, 1875262524100216),
  (4906428109, 1916427587269247),
  (5884749122, 1956984708131463),
  (6952008408, 1996878619204425),
  (8108205969, 2036054053005696),
  (9353341804, 2074455742052840),
  (10687415912, 2112028418863417),
  (15213725545, 2148716815954992),
  (20353436785, 2184465665845126),
  (26133276529, 2219219701051380),
  (32579962110, 2252923654091316),
  (1313631336, 1791716513148522),
  (3496121194, 1834373798343372),
  (4489102362, 1876588943678717),
  (5606206176, 1918306681672126),
  (6847432636, 1959471744841157),
  (8212781742, 2000028865703373),
  (9702253493, 2039922776776335),
  (11315847891, 2079098210577606),
  (13053564935, 2117499899624750),
  (18312802345, 2155072576435327),
  (24295715006, 2191760973526902),
  (31033399494, 2227509823417036),
  (38556937738, 2262263858623290),
  (46897400873, 2295967811663226),
  (2326159377, 1877031083538222),
  (5973687396, 1919246228873567),
  (7460227116, 1960963966866976),
  (9111937917, 2002129030036007),
  (10928819798, 2042686150898223),
  (12910872759, 2082580061971185),
  (15058096800, 2121755495772456),
  (21004115232, 2160157184819600),
  (27787281372, 2197729861630177)
]

def k3Chunk2 : List (Nat × Nat) := [
  (35443083829, 2234418258721752),
  (44006988903, 2270167108611886),
  (53514446785, 2304921143818140),
  (63801631012, 2338625096858076),
  (3835178002, 1961461374208912),
  (9579108191, 2003179112202321),
  (11699943953, 2044344175371352),
  (14032863291, 2084901296233568),
  (16577866206, 2124795207306530),
  (23146169334, 2163970641107801),
  (30668168800, 2202372330154945),
  (39183766225, 2239945006965522),
  (48732829244, 2276633404057097),
  (59355201498, 2312382253947231),
  (71090709303, 2347136289153485),
  (83463233116, 2380840242193421),
  (5981424700, 2044896850195730),
  (14611450744, 2086061913364761),
  (17524912221, 2126619034226977),
  (24633014330, 2166512945299939),
  (32814359634, 2205688379101210),
  (42113286875, 2244090068148354),
  (52574082689, 2281662744958931),
  (64240997895, 2318351142050506),
  (77158258022, 2354099991940640),
  (91266968789, 2388854027146894),
  (106023732490, 2422557980186830),
  (8923229144, 2127226976533792),
  (25394073997, 2167784097396008),
  (34137417116, 2207678008468970),
  (44125295539, 2246853442270241),
  (55406436364, 2285255131317385),
  (68029512828, 2322827808127962),
  (82043161136, 2359516205219537),
  (97495991355, 2395265055109671),
  (113924376544, 2430019090315925),
  (131566899081, 2463723043355861),
  (17292162404, 2208341218258224),
  (45148988678, 2248235129331186),
  (57141262189, 2287410563132457),
  (70614259993, 2325812252179601),
  (85621042127, 2363384928990178),
  (102214631072, 2400073326081753),
  (120234681615, 2435822175971887),
  (139381167890, 2470576211178141),
  (160176458245, 2504280164218077),
  (28862718673, 2288129040404148),
  (71924344818, 2327304474205419),
  (87803211387, 2365706163252563),
  (105419483071, 2403278840063140),
  (124830568577, 2439967237154715),
  (145365829821, 2475716087044849),
  (167716700267, 2510470122251103),
  (191936107905, 2544174075291039),
  (44268252821, 2366479908006690),
  (107039627794, 2404881597053834),
  (127495541680, 2442454273864411),
  (149414603816, 2479142670955986),
  (173191095654, 2514891520846120),
  (199010298134, 2549645556052374),
  (226929528342, 2583349509092310),
  (64194885827, 2443283286100978),
  (151456685244, 2480855962911555),
  (176511123299, 2517544360003130)
]

def k3Chunk3 : List (Nat × Nat) := [
  (203785411122, 2553293209893264),
  (233341263957, 2588047245099518),
  (265240388079, 2621751198139454),
  (88811848188, 2518428639722132),
  (206190658893, 2555117036813707),
  (237223687293, 2590865886703841),
  (270788885087, 2625619921910095),
  (306952347552, 2659323874950031),
  (119261862186, 2591805433905282),
  (273580820449, 2627554283795416),
  (311432438202, 2662308319001670),
  (352149061495, 2696012272041606),
  (156465848097, 2663303133685550),
  (355351192272, 2698057168891804),
  (400914180516, 2731761121931740),
  (201312205295, 2732811204098058),
  (453331352188, 2766515157137994),
  (254742110903, 2800219110177930)
]

def k3Table : List (Nat × Nat) := k3Chunk0 ++ k3Chunk1 ++ k3Chunk2 ++ k3Chunk3

theorem k3Table_eq : k3Table = mkK3Terms := by decide +kernel

def hiIsoN : Nat := r1N * r0D - r0N * r1D
def hiIsoD : Nat := r0D * r1D * N2
def hIsoLo : Nat := ratLo hiIsoN hiIsoD
def twoPiLo : Nat := 2 * piLo
def sixteenPi2Lo : Nat := 16 * mulLo piLo piLo

def sumExpTerms (r3Hi : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, c) :: rest => mulLo w (expNegLo (mulHi c r3Hi)) + sumExpTerms r3Hi rest

def isoPanelLo (idx : Nat) : Nat :=
  let rmN := 2 * r0N * r1D * N2 + (2 * idx + 1) * hiIsoN
  let rmD := 2 * hiIsoD
  let rm3Lo := ratLo (rmN * rmN * rmN) (rmD * rmD * rmD)
  let rm3Hi := ratHi (rmN * rmN * rmN) (rmD * rmD * rmD)
  let rbN := r0N * r1D * N2 + (idx + 1) * hiIsoN
  let rbD := hiIsoD
  let rb3Lo := ratLo (rbN * rbN * rbN) (rbD * rbD * rbD)
  let rb3Hi := ratHi (rbN * rbN * rbN) (rbD * rbD * rbD)
  let k1 := expNegLo (mulHi v1Hi rm3Hi)
  let s2 := sumExpTerms rm3Hi k2Table
  let k2 := mulLo (mulLo twoPiLo rm3Lo) s2
  let s3 := sumExpTerms rb3Hi k3Table
  let k3 := mulLo (mulLo sixteenPi2Lo (mulLo rb3Lo rb3Lo)) s3
  mulLo hIsoLo (k1 + k2 + k3)

def isoTotalLo : Nat := 2432949538302
def emstTotalLo : Nat := 179867073792787

theorem emst_gt_6390 : ratHi 6390 10000 < emstTotalLo := by decide +kernel
theorem emst_total_eq : baseTotalLo + bypassTotalLo + isoTotalLo = emstTotalLo := by decide +kernel

end Poisson109b
