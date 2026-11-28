import OMAStatements.S_oeis_a263511
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order

/- Michael Terhoeven's conjecture in OEIS A263511 fails at index 9.
A degree-85 integer polynomial annihilates the rational adjacency
matrix of the side-17 grid. Rule 155 gives a cumulative count of 87.
The finite computations below check all graph relations
and the polynomial recurrence directly in the Lean kernel. -/

namespace A263511Cert

def sparseNeighbors : Array (List Nat) := #[
  [1, 2],
  [0, 2, 3, 4],
  [0, 1, 4, 5],
  [1, 4, 6, 7],
  [1, 2, 3, 5, 7, 8],
  [2, 4, 8, 9],
  [3, 7, 10, 11],
  [3, 4, 6, 8, 11, 12],
  [4, 5, 7, 9, 12, 13],
  [5, 8, 13, 14],
  [6, 11, 15, 16],
  [6, 7, 10, 12, 16, 17],
  [7, 8, 11, 13, 17, 18],
  [8, 9, 12, 14, 18, 19],
  [9, 13, 19, 20],
  [10, 16, 21, 22],
  [10, 11, 15, 17, 22, 23],
  [11, 12, 16, 18, 23, 24],
  [12, 13, 17, 19, 24, 25],
  [13, 14, 18, 20, 25, 26],
  [14, 19, 26, 27],
  [15, 22, 28, 29],
  [15, 16, 21, 23, 29, 30],
  [16, 17, 22, 24, 30, 31],
  [17, 18, 23, 25, 31, 32],
  [18, 19, 24, 26, 32, 33],
  [19, 20, 25, 27, 33, 34],
  [20, 26, 34, 35],
  [21, 29, 36, 37],
  [21, 22, 28, 30, 37, 38],
  [22, 23, 29, 31, 38, 39],
  [23, 24, 30, 32, 39, 40],
  [24, 25, 31, 33, 40, 41],
  [25, 26, 32, 34, 41, 42],
  [26, 27, 33, 35, 42, 43],
  [27, 34, 43, 44],
  [28, 37, 45, 46],
  [28, 29, 36, 38, 46, 47],
  [29, 30, 37, 39, 47, 48],
  [30, 31, 38, 40, 48, 49],
  [31, 32, 39, 41, 49, 50],
  [32, 33, 40, 42, 50, 51],
  [33, 34, 41, 43, 51, 52],
  [34, 35, 42, 44, 52, 53],
  [35, 43, 53, 54],
  [36, 46, 55, 56],
  [36, 37, 45, 47, 56, 57],
  [37, 38, 46, 48, 57, 58],
  [38, 39, 47, 49, 58, 59],
  [39, 40, 48, 50, 59, 60],
  [40, 41, 49, 51, 60, 61],
  [41, 42, 50, 52, 61, 62],
  [42, 43, 51, 53, 62, 63],
  [43, 44, 52, 54, 63, 64],
  [44, 53, 64, 65],
  [45, 56, 66, 67],
  [45, 46, 55, 57, 67, 68],
  [46, 47, 56, 58, 68, 69],
  [47, 48, 57, 59, 69, 70],
  [48, 49, 58, 60, 70, 71],
  [49, 50, 59, 61, 71, 72],
  [50, 51, 60, 62, 72, 73],
  [51, 52, 61, 63, 73, 74],
  [52, 53, 62, 64, 74, 75],
  [53, 54, 63, 65, 75, 76],
  [54, 64, 76, 77],
  [55, 67, 78, 79],
  [55, 56, 66, 68, 79, 80],
  [56, 57, 67, 69, 80, 81],
  [57, 58, 68, 70, 81, 82],
  [58, 59, 69, 71, 82, 83],
  [59, 60, 70, 72, 83, 84],
  [60, 61, 71, 73, 84, 85],
  [61, 62, 72, 74, 85, 86],
  [62, 63, 73, 75, 86, 87],
  [63, 64, 74, 76, 87, 88],
  [64, 65, 75, 77, 88, 89],
  [65, 76, 89, 90],
  [66, 79, 91, 92],
  [66, 67, 78, 80, 92, 93],
  [67, 68, 79, 81, 93, 94],
  [68, 69, 80, 82, 94, 95],
  [69, 70, 81, 83, 95, 96],
  [70, 71, 82, 84, 96, 97],
  [71, 72, 83, 85, 97, 98],
  [72, 73, 84, 86, 98, 99],
  [73, 74, 85, 87, 99, 100],
  [74, 75, 86, 88, 100, 101],
  [75, 76, 87, 89, 101, 102],
  [76, 77, 88, 90, 102, 103],
  [77, 89, 103, 104],
  [78, 92, 105, 106],
  [78, 79, 91, 93, 106, 107],
  [79, 80, 92, 94, 107, 108],
  [80, 81, 93, 95, 108, 109],
  [81, 82, 94, 96, 109, 110],
  [82, 83, 95, 97, 110, 111],
  [83, 84, 96, 98, 111, 112],
  [84, 85, 97, 99, 112, 113],
  [85, 86, 98, 100, 113, 114],
  [86, 87, 99, 101, 114, 115],
  [87, 88, 100, 102, 115, 116],
  [88, 89, 101, 103, 116, 117],
  [89, 90, 102, 104, 117, 118],
  [90, 103, 118, 119],
  [91, 106, 120, 121],
  [91, 92, 105, 107, 121, 122],
  [92, 93, 106, 108, 122, 123],
  [93, 94, 107, 109, 123, 124],
  [94, 95, 108, 110, 124, 125],
  [95, 96, 109, 111, 125, 126],
  [96, 97, 110, 112, 126, 127],
  [97, 98, 111, 113, 127, 128],
  [98, 99, 112, 114, 128, 129],
  [99, 100, 113, 115, 129, 130],
  [100, 101, 114, 116, 130, 131],
  [101, 102, 115, 117, 131, 132],
  [102, 103, 116, 118, 132, 133],
  [103, 104, 117, 119, 133, 134],
  [104, 118, 134, 135],
  [105, 121, 136, 137],
  [105, 106, 120, 122, 137, 138],
  [106, 107, 121, 123, 138, 139],
  [107, 108, 122, 124, 139, 140],
  [108, 109, 123, 125, 140, 141],
  [109, 110, 124, 126, 141, 142],
  [110, 111, 125, 127, 142, 143],
  [111, 112, 126, 128, 143, 144],
  [112, 113, 127, 129, 144, 145],
  [113, 114, 128, 130, 145, 146],
  [114, 115, 129, 131, 146, 147],
  [115, 116, 130, 132, 147, 148],
  [116, 117, 131, 133, 148, 149],
  [117, 118, 132, 134, 149, 150],
  [118, 119, 133, 135, 150, 151],
  [119, 134, 151, 152],
  [120, 137, 153, 154],
  [120, 121, 136, 138, 154, 155],
  [121, 122, 137, 139, 155, 156],
  [122, 123, 138, 140, 156, 157],
  [123, 124, 139, 141, 157, 158],
  [124, 125, 140, 142, 158, 159],
  [125, 126, 141, 143, 159, 160],
  [126, 127, 142, 144, 160, 161],
  [127, 128, 143, 145, 161, 162],
  [128, 129, 144, 146, 162, 163],
  [129, 130, 145, 147, 163, 164],
  [130, 131, 146, 148, 164, 165],
  [131, 132, 147, 149, 165, 166],
  [132, 133, 148, 150, 166, 167],
  [133, 134, 149, 151, 167, 168],
  [134, 135, 150, 152, 168, 169],
  [135, 151, 169, 170],
  [136, 154],
  [136, 137, 153, 155],
  [137, 138, 154, 156],
  [138, 139, 155, 157],
  [139, 140, 156, 158],
  [140, 141, 157, 159],
  [141, 142, 158, 160],
  [142, 143, 159, 161],
  [143, 144, 160, 162],
  [144, 145, 161, 163],
  [145, 146, 162, 164],
  [146, 147, 163, 165],
  [147, 148, 164, 166],
  [148, 149, 165, 167],
  [149, 150, 166, 168],
  [150, 151, 167, 169],
  [151, 152, 168, 170],
  [152, 169]]

def coeffs : List Int := [
  73277250781184,
  4631891870547968,
  55218047495188480,
  -347680572343590912,
  -7981220249337637888,
  -21367437428893966336,
  248770222483299987712,
  1725949456402903569920,
  732019683899868045632,
  -28634565457883126064512,
  -102406787231020270432784,
  11115060567891258665248,
  888548559228200332101040,
  1897339669494427638717488,
  -1323162408943602256874748,
  -11598684382857366563103816,
  -13391378281794372418310708,
  21995287832385214722214020,
  72401247718196020698838367,
  29951209288193619215942938,
  -143858254953672584564782430,
  -221516271132651079868480139,
  60692847184644940885745975,
  449913102798233592131733756,
  297527379321711333221069029,
  -408886332578262690961110557,
  -707914593544478651034210066,
  -19983894391329415287749385,
  765772807460433848032038239,
  510803215632927045791911856,
  -401411192351857751725735254,
  -664436909602434510066148971,
  -41329631584926346885944825,
  461976912633723748412850204,
  249489265736334698491192676,
  -174675287735835817694857847,
  -219215850232862353687472737,
  4785179884256617743475850,
  111325963850145193373326728,
  38277148675260456929050657,
  -35043925824869419052005567,
  -26887376935566730116262990,
  4914235176874897961512315,
  10900676411895985508155045,
  1395451909400126846503585,
  -2987438931147622240898977,
  -1139519494144307519270974,
  537814800205694418252395,
  405575703424964395196666,
  -42374824592512607548206,
  -97831986347361140506915,
  -9334464565631594424872,
  17305076581574884350065,
  4522594671934137528693,
  -2239867110871147971388,
  -1040392582746346324633,
  192366494761590780953,
  168712252023193714150,
  -5168086925219400267,
  -21026319344010903183,
  -1543936560684527337,
  2076308902510770305,
  331114000933716360,
  -164055269749192495,
  -40079252948063560,
  10345823504813144,
  3553292239826478,
  -513353644760780,
  -246920315246637,
  19425083259512,
  13796798684603,
  -525142755005,
  -625368713130,
  8650002265,
  22957981485,
  -46741804,
  -674350858,
  399255,
  15420822,
  -121762,
  -260075,
  5756,
  2895,
  -119,
  -16,
  1]

end A263511Cert

namespace A263511Cert

open Polynomial

/-- Coefficients are listed in ascending degree, starting with the constant. -/
noncomputable def evalPoly : List ℤ → Polynomial ℚ
  | [] => 0
  | c :: cs => C (c : ℚ) + X * evalPoly cs

theorem evalPoly_natDegree (cs : List ℤ) : (evalPoly cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalPoly]
    | cons b bs =>
      change (C (c : ℚ) + X * evalPoly (b::bs)).natDegree ≤ (c::b::bs).length-1
      apply natDegree_add_le_of_degree_le (by simp)
      have hm := natDegree_mul_le (p := (X : Polynomial ℚ)) (q := evalPoly (b::bs))
      simp only [natDegree_X, List.length_cons] at hm ih ⊢
      omega

theorem evalPoly_ne_zero_of_mem {cs : List ℤ} {v : ℤ} (hv : v ∈ cs) (hn : v ≠ 0) :
    evalPoly cs ≠ 0 := by
  induction cs with
  | nil => simp at hv
  | cons c cs ih =>
    intro hz
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 0) hz
    have hc : (c : ℚ) = 0 := by simpa [evalPoly] using hcoeff
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact hn (by exact_mod_cast hc)
    · apply ih hmem
      have hx : (X : Polynomial ℚ) * evalPoly cs = 0 := by simpa [evalPoly, hc] using hz
      exact (mul_eq_zero.mp hx).resolve_left X_ne_zero

theorem minpoly_natDegree_le {B : Type*} [Ring B] [Algebra ℚ B] (A : B) (cs : List ℤ)
    (hnz : evalPoly cs ≠ 0) (hval : aeval A (evalPoly cs) = 0) :
    (minpoly ℚ A).natDegree ≤ cs.length - 1 :=
  (natDegree_le_of_dvd (minpoly.dvd ℚ A hval) hnz).trans (evalPoly_natDegree cs)

theorem aeval_evalPoly_cons {B : Type*} [Ring B] [Algebra ℚ B] (A : B) (c : ℤ) (cs : List ℤ) :
    aeval A (evalPoly (c::cs)) = (c : B) + A * aeval A (evalPoly cs) := by
  simp [evalPoly]


end A263511Cert

namespace A263511Cert

open Polynomial

/-- One sparse matrix-vector multiply, with the constant coefficient added at row `j`. -/
def sparseStep (neigh : Array (List Nat)) (N : Nat) (x : Array ℤ) (c : ℤ) (j : Nat) : Array ℤ :=
  ((List.range N).map (fun i => (neigh[i]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 +
    (if i = j then c else 0))).toArray

/-- Integer coefficients in ascending order, evaluated on the `j`-th basis column. -/
def para (neigh : Array (List Nat)) (N j : Nat) : List ℤ → Array ℤ
  | [] => #[]
  | c :: cs => sparseStep neigh N (para neigh N j cs) c j

theorem sparseStep_get (neigh : Array (List Nat)) (N : Nat) (x : Array ℤ)
    (c : ℤ) (j : Nat) (i : Fin N) :
    (sparseStep neigh N x c j)[i.val]?.getD 0 =
      (neigh[i.val]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 + (if i.val = j then c else 0) := by
  simp [sparseStep, i.isLt]

theorem para_apply {N : Nat} (A : Matrix (Fin N) (Fin N) ℚ) (neigh : Array (List Nat))
    (hrow : ∀ (x : Array ℤ) (i : Fin N),
      (A.mulVec (fun k => ((x[k.val]?.getD 0 : ℤ) : ℚ))) i =
        (((neigh[i.val]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 : ℤ) : ℚ))
    (cs : List ℤ) (j i : Fin N) :
    (((para neigh N j.val cs)[i.val]?.getD 0 : ℤ) : ℚ) = (aeval A (evalPoly cs)) i j := by
  induction cs generalizing i with
  | nil => simp [para, evalPoly]
  | cons c cs ih =>
    rw [para, sparseStep_get, Int.cast_add, ← hrow, aeval_evalPoly_cons, Matrix.add_apply,
      Matrix.intCast_apply, add_comm]
    have eqcol : (fun k : Fin N => (((para neigh N j.val cs)[k.val]?.getD 0 : ℤ) : ℚ)) =
        (fun k => (aeval A (evalPoly cs)) k j) := funext ih
    rw [eqcol]
    congr 1
    · by_cases h : i = j
      · subst i; simp
      · simp [h, show i.val ≠ j.val from fun he => h (Fin.ext he)]

theorem aeval_eq_zero_of_para {N : Nat} (A : Matrix (Fin N) (Fin N) ℚ)
    (neigh : Array (List Nat))
    (hrow : ∀ (x : Array ℤ) (i : Fin N),
      (A.mulVec (fun k => ((x[k.val]?.getD 0 : ℤ) : ℚ))) i =
        (((neigh[i.val]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 : ℤ) : ℚ))
    (cs : List ℤ) (hz : ∀ j i : Fin N, (para neigh N j.val cs)[i.val]?.getD 0 = 0) :
    aeval A (evalPoly cs) = 0 := by
  ext i j
  rw [← para_apply A neigh hrow cs j i, hz]
  rfl


theorem getD_zero_of_all {x : Array ℤ} (hz : x.all (· == 0) = true) (i : Nat) :
    x[i]?.getD 0 = 0 := by
  cases h : x[i]? with
  | none => rfl
  | some v => simpa using (Array.all_eq_true'.mp hz v (Array.mem_of_getElem? h))

theorem aeval_eq_zero_of_columns {N : Nat} (A : Matrix (Fin N) (Fin N) ℚ)
    (neigh : Array (List Nat))
    (hrow : ∀ (x : Array ℤ) (i : Fin N),
      (A.mulVec (fun k => ((x[k.val]?.getD 0 : ℤ) : ℚ))) i =
        (((neigh[i.val]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 : ℤ) : ℚ))
    (cs : List ℤ) (hz : ∀ j : Fin N, (para neigh N j.val cs).all (· == 0) = true) :
    aeval A (evalPoly cs) = 0 :=
  aeval_eq_zero_of_para A neigh hrow cs (fun j i => getD_zero_of_all (hz j) i.val)


end A263511Cert

namespace A263511Cert

def upNeighbors : Array (List Nat) := #[
  [2],
  [0, 4],
  [1, 5],
  [1, 7],
  [2, 3, 8],
  [4, 9],
  [3, 11],
  [4, 6, 12],
  [5, 7, 13],
  [8, 14],
  [6, 16],
  [7, 10, 17],
  [8, 11, 18],
  [9, 12, 19],
  [13, 20],
  [10, 22],
  [11, 15, 23],
  [12, 16, 24],
  [13, 17, 25],
  [14, 18, 26],
  [19, 27],
  [15, 29],
  [16, 21, 30],
  [17, 22, 31],
  [18, 23, 32],
  [19, 24, 33],
  [20, 25, 34],
  [26, 35],
  [21, 37],
  [22, 28, 38],
  [23, 29, 39],
  [24, 30, 40],
  [25, 31, 41],
  [26, 32, 42],
  [27, 33, 43],
  [34, 44],
  [28, 46],
  [29, 36, 47],
  [30, 37, 48],
  [31, 38, 49],
  [32, 39, 50],
  [33, 40, 51],
  [34, 41, 52],
  [35, 42, 53],
  [43, 54],
  [36, 56],
  [37, 45, 57],
  [38, 46, 58],
  [39, 47, 59],
  [40, 48, 60],
  [41, 49, 61],
  [42, 50, 62],
  [43, 51, 63],
  [44, 52, 64],
  [53, 65],
  [45, 67],
  [46, 55, 68],
  [47, 56, 69],
  [48, 57, 70],
  [49, 58, 71],
  [50, 59, 72],
  [51, 60, 73],
  [52, 61, 74],
  [53, 62, 75],
  [54, 63, 76],
  [64, 77],
  [55, 79],
  [56, 66, 80],
  [57, 67, 81],
  [58, 68, 82],
  [59, 69, 83],
  [60, 70, 84],
  [61, 71, 85],
  [62, 72, 86],
  [63, 73, 87],
  [64, 74, 88],
  [65, 75, 89],
  [76, 90],
  [66, 92],
  [67, 78, 93],
  [68, 79, 94],
  [69, 80, 95],
  [70, 81, 96],
  [71, 82, 97],
  [72, 83, 98],
  [73, 84, 99],
  [74, 85, 100],
  [75, 86, 101],
  [76, 87, 102],
  [77, 88, 103],
  [89, 104],
  [78, 106],
  [79, 91, 107],
  [80, 92, 108],
  [81, 93, 109],
  [82, 94, 110],
  [83, 95, 111],
  [84, 96, 112],
  [85, 97, 113],
  [86, 98, 114],
  [87, 99, 115],
  [88, 100, 116],
  [89, 101, 117],
  [90, 102, 118],
  [103, 119],
  [91, 121],
  [92, 105, 122],
  [93, 106, 123],
  [94, 107, 124],
  [95, 108, 125],
  [96, 109, 126],
  [97, 110, 127],
  [98, 111, 128],
  [99, 112, 129],
  [100, 113, 130],
  [101, 114, 131],
  [102, 115, 132],
  [103, 116, 133],
  [104, 117, 134],
  [118, 135],
  [105, 137],
  [106, 120, 138],
  [107, 121, 139],
  [108, 122, 140],
  [109, 123, 141],
  [110, 124, 142],
  [111, 125, 143],
  [112, 126, 144],
  [113, 127, 145],
  [114, 128, 146],
  [115, 129, 147],
  [116, 130, 148],
  [117, 131, 149],
  [118, 132, 150],
  [119, 133, 151],
  [134, 152],
  [120, 154],
  [121, 136, 155],
  [122, 137, 156],
  [123, 138, 157],
  [124, 139, 158],
  [125, 140, 159],
  [126, 141, 160],
  [127, 142, 161],
  [128, 143, 162],
  [129, 144, 163],
  [130, 145, 164],
  [131, 146, 165],
  [132, 147, 166],
  [133, 148, 167],
  [134, 149, 168],
  [135, 150, 169],
  [151, 170],
  [136],
  [137, 153],
  [138, 154],
  [139, 155],
  [140, 156],
  [141, 157],
  [142, 158],
  [143, 159],
  [144, 160],
  [145, 161],
  [146, 162],
  [147, 163],
  [148, 164],
  [149, 165],
  [150, 166],
  [151, 167],
  [152, 168],
  [169]]

def downNeighbors : Array (List Nat) := #[
  [1],
  [2, 3],
  [0, 4],
  [4, 6],
  [1, 5, 7],
  [2, 8],
  [7, 10],
  [3, 8, 11],
  [4, 9, 12],
  [5, 13],
  [11, 15],
  [6, 12, 16],
  [7, 13, 17],
  [8, 14, 18],
  [9, 19],
  [16, 21],
  [10, 17, 22],
  [11, 18, 23],
  [12, 19, 24],
  [13, 20, 25],
  [14, 26],
  [22, 28],
  [15, 23, 29],
  [16, 24, 30],
  [17, 25, 31],
  [18, 26, 32],
  [19, 27, 33],
  [20, 34],
  [29, 36],
  [21, 30, 37],
  [22, 31, 38],
  [23, 32, 39],
  [24, 33, 40],
  [25, 34, 41],
  [26, 35, 42],
  [27, 43],
  [37, 45],
  [28, 38, 46],
  [29, 39, 47],
  [30, 40, 48],
  [31, 41, 49],
  [32, 42, 50],
  [33, 43, 51],
  [34, 44, 52],
  [35, 53],
  [46, 55],
  [36, 47, 56],
  [37, 48, 57],
  [38, 49, 58],
  [39, 50, 59],
  [40, 51, 60],
  [41, 52, 61],
  [42, 53, 62],
  [43, 54, 63],
  [44, 64],
  [56, 66],
  [45, 57, 67],
  [46, 58, 68],
  [47, 59, 69],
  [48, 60, 70],
  [49, 61, 71],
  [50, 62, 72],
  [51, 63, 73],
  [52, 64, 74],
  [53, 65, 75],
  [54, 76],
  [67, 78],
  [55, 68, 79],
  [56, 69, 80],
  [57, 70, 81],
  [58, 71, 82],
  [59, 72, 83],
  [60, 73, 84],
  [61, 74, 85],
  [62, 75, 86],
  [63, 76, 87],
  [64, 77, 88],
  [65, 89],
  [79, 91],
  [66, 80, 92],
  [67, 81, 93],
  [68, 82, 94],
  [69, 83, 95],
  [70, 84, 96],
  [71, 85, 97],
  [72, 86, 98],
  [73, 87, 99],
  [74, 88, 100],
  [75, 89, 101],
  [76, 90, 102],
  [77, 103],
  [92, 105],
  [78, 93, 106],
  [79, 94, 107],
  [80, 95, 108],
  [81, 96, 109],
  [82, 97, 110],
  [83, 98, 111],
  [84, 99, 112],
  [85, 100, 113],
  [86, 101, 114],
  [87, 102, 115],
  [88, 103, 116],
  [89, 104, 117],
  [90, 118],
  [106, 120],
  [91, 107, 121],
  [92, 108, 122],
  [93, 109, 123],
  [94, 110, 124],
  [95, 111, 125],
  [96, 112, 126],
  [97, 113, 127],
  [98, 114, 128],
  [99, 115, 129],
  [100, 116, 130],
  [101, 117, 131],
  [102, 118, 132],
  [103, 119, 133],
  [104, 134],
  [121, 136],
  [105, 122, 137],
  [106, 123, 138],
  [107, 124, 139],
  [108, 125, 140],
  [109, 126, 141],
  [110, 127, 142],
  [111, 128, 143],
  [112, 129, 144],
  [113, 130, 145],
  [114, 131, 146],
  [115, 132, 147],
  [116, 133, 148],
  [117, 134, 149],
  [118, 135, 150],
  [119, 151],
  [137, 153],
  [120, 138, 154],
  [121, 139, 155],
  [122, 140, 156],
  [123, 141, 157],
  [124, 142, 158],
  [125, 143, 159],
  [126, 144, 160],
  [127, 145, 161],
  [128, 146, 162],
  [129, 147, 163],
  [130, 148, 164],
  [131, 149, 165],
  [132, 150, 166],
  [133, 151, 167],
  [134, 152, 168],
  [135, 169],
  [154],
  [136, 155],
  [137, 156],
  [138, 157],
  [139, 158],
  [140, 159],
  [141, 160],
  [142, 161],
  [143, 162],
  [144, 163],
  [145, 164],
  [146, 165],
  [147, 166],
  [148, 167],
  [149, 168],
  [150, 169],
  [151, 170],
  [152]]

def forcingSource : Array (Nat × Bool) := #[
  (0, false),
  (0, false),
  (0, true),
  (1, false),
  (1, true),
  (2, true),
  (3, false),
  (3, true),
  (4, true),
  (5, true),
  (6, false),
  (6, true),
  (7, true),
  (8, true),
  (9, true),
  (10, false),
  (10, true),
  (11, true),
  (12, true),
  (13, true),
  (14, true),
  (15, false),
  (15, true),
  (16, true),
  (17, true),
  (18, true),
  (19, true),
  (20, true),
  (21, false),
  (21, true),
  (22, true),
  (23, true),
  (24, true),
  (25, true),
  (26, true),
  (27, true),
  (28, false),
  (28, true),
  (29, true),
  (30, true),
  (31, true),
  (32, true),
  (33, true),
  (34, true),
  (35, true),
  (36, false),
  (36, true),
  (37, true),
  (38, true),
  (39, true),
  (40, true),
  (41, true),
  (42, true),
  (43, true),
  (44, true),
  (45, false),
  (45, true),
  (46, true),
  (47, true),
  (48, true),
  (49, true),
  (50, true),
  (51, true),
  (52, true),
  (53, true),
  (54, true),
  (55, false),
  (55, true),
  (56, true),
  (57, true),
  (58, true),
  (59, true),
  (60, true),
  (61, true),
  (62, true),
  (63, true),
  (64, true),
  (65, true),
  (66, false),
  (66, true),
  (67, true),
  (68, true),
  (69, true),
  (70, true),
  (71, true),
  (72, true),
  (73, true),
  (74, true),
  (75, true),
  (76, true),
  (77, true),
  (78, false),
  (78, true),
  (79, true),
  (80, true),
  (81, true),
  (82, true),
  (83, true),
  (84, true),
  (85, true),
  (86, true),
  (87, true),
  (88, true),
  (89, true),
  (90, true),
  (91, false),
  (91, true),
  (92, true),
  (93, true),
  (94, true),
  (95, true),
  (96, true),
  (97, true),
  (98, true),
  (99, true),
  (100, true),
  (101, true),
  (102, true),
  (103, true),
  (104, true),
  (105, false),
  (105, true),
  (106, true),
  (107, true),
  (108, true),
  (109, true),
  (110, true),
  (111, true),
  (112, true),
  (113, true),
  (114, true),
  (115, true),
  (116, true),
  (117, true),
  (118, true),
  (119, true),
  (120, false),
  (120, true),
  (121, true),
  (122, true),
  (123, true),
  (124, true),
  (125, true),
  (126, true),
  (127, true),
  (128, true),
  (129, true),
  (130, true),
  (131, true),
  (132, true),
  (133, true),
  (134, true),
  (135, true),
  (136, false),
  (136, true),
  (137, true),
  (138, true),
  (139, true),
  (140, true),
  (141, true),
  (142, true),
  (143, true),
  (144, true),
  (145, true),
  (146, true),
  (147, true),
  (148, true),
  (149, true),
  (150, true),
  (151, true),
  (152, true)]

end A263511Cert

namespace A263511Cert

def directedMatrix (t : Array (List Nat)) : Matrix (Fin 171) (Fin 171) ℚ :=
  fun i j => if i.val ∈ t[j.val]?.getD [] then 1 else 0

abbrev upMatrix := directedMatrix upNeighbors

abbrev downMatrix := directedMatrix downNeighbors

end A263511Cert

namespace A263511Cert

def sourceAt (v : Fin 171) : ℕ × Bool := forcingSource[v.val]?.getD (0, false)

def orientedSupport (b : Bool) (a : ℕ) : List ℕ :=
  if b then upNeighbors[a]?.getD [] else downNeighbors[a]?.getD []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem sourceAt_valid : ∀ v : Fin 171, v ≠ 0 →
    (sourceAt v).1 < v.val ∧
    v.val ∈ orientedSupport (sourceAt v).2 (sourceAt v).1 ∧
    (orientedSupport (sourceAt v).2 (sourceAt v).1).all (· ≤ v.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem grid_propagation (v : Fin 171) (hv : v ≠ 0) :
    ∃ a : Fin 171, a.val < v.val ∧
      ((upMatrix v a = 1 ∧ ∀ k, k ≠ v → upMatrix k a ≠ 0 → k.val < v.val) ∨
       (downMatrix v a = 1 ∧ ∀ k, k ≠ v → downMatrix k a ≠ 0 → k.val < v.val)) := by
  obtain ⟨ha, hmem, hle⟩ := sourceAt_valid v hv
  let a : Fin 171 := ⟨(sourceAt v).1, ha.trans v.isLt⟩
  refine ⟨a, ha, ?_⟩
  have hlt (k : Fin 171) (hne : k ≠ v) (hk : k.val ∈ orientedSupport (sourceAt v).2 a.val) :
      k.val < v.val := by
    have h := List.all_eq_true.mp hle k.val hk
    exact lt_of_le_of_ne (of_decide_eq_true h) (fun e => hne (Fin.ext e))
  cases hdir : (sourceAt v).2 with
  | false =>
    right
    simp only [orientedSupport, hdir, Bool.false_eq_true, if_false] at hmem hlt
    constructor
    · exact if_pos hmem
    · intro k hne hk
      apply hlt k hne
      by_contra hn
      exact hk (if_neg hn)
  | true =>
    left
    simp only [orientedSupport, hdir, if_true] at hmem hlt
    constructor
    · exact if_pos hmem
    · intro k hne hk
      apply hlt k hne
      by_contra hn
      exact hk (if_neg hn)


end A263511Cert

namespace A263511Cert

private def walkCount (t s : Array (List Nat)) (i j : Nat) : Nat :=
  ∑ k ∈ (s[j]?.getD []).toFinset, if i ∈ t[k]?.getD [] then 1 else 0

private theorem orientedFinSum (f : ℕ → ℚ) (n : ℕ) :
    (∑ j : Fin n, f j.val) = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simpa using congrArg (fun a => a + f n) ih

private theorem directedProductEntry (t s : Array (List Nat)) (i j : Fin 171)
    (hs : (s[j.val]?.getD []).toFinset ⊆ Finset.range 171) :
    (directedMatrix t * directedMatrix s) i j = (walkCount t s i.val j.val : ℚ) := by
  let f := fun k : ℕ => (if i.val ∈ t[k]?.getD [] then 1 else 0 : ℚ)
  let l := (s[j.val]?.getD []).toFinset
  calc
    _ = ∑ k : Fin 171, (if k.val ∈ l then f k.val else 0) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k.val ∈ s[j.val]?.getD [] <;> simp [directedMatrix, l, f, h]
    _ = ∑ k ∈ Finset.range 171, (if k ∈ l then f k else 0) :=
      orientedFinSum (fun k => if k ∈ l then f k else 0) _
    _ = ∑ k ∈ l, f k := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
    _ = _ := by simp [walkCount, l, f, Nat.cast_sum, apply_ite]

set_option maxRecDepth 10000 in
private theorem up_range : ∀ j : Fin 171, (upNeighbors[j.val]?.getD []).toFinset ⊆ Finset.range 171 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem down_range : ∀ j : Fin 171, (downNeighbors[j.val]?.getD []).toFinset ⊆ Finset.range 171 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem sameWalks : ∀ i j : Fin 171,
    walkCount upNeighbors downNeighbors i.val j.val = walkCount downNeighbors upNeighbors i.val j.val := by
  decide +kernel

theorem oriented_comm : upMatrix * downMatrix = downMatrix * upMatrix := by
  ext i j
  rw [directedProductEntry upNeighbors downNeighbors i j (down_range j),
      directedProductEntry downNeighbors upNeighbors i j (up_range j), sameWalks]


end A263511Cert

namespace A263511Cert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem adj_decomposes : OMA.S_oeis_a263511.adj 17 = upMatrix + downMatrix := by
  have h : ∀ i j : Fin 171,
      (if OMA.S_oeis_a263511.adjacent i.val j.val then 1 else 0 : ℕ) =
        (if i.val ∈ upNeighbors[j.val]?.getD [] then 1 else 0) +
        (if i.val ∈ downNeighbors[j.val]?.getD [] then 1 else 0) := by
    decide +kernel
  apply Matrix.ext
  intro i j
  have hv := h i j
  change (if OMA.S_oeis_a263511.adjacent i.val j.val then 1 else 0 : ℚ) =
    (if i.val ∈ upNeighbors[j.val]?.getD [] then 1 else 0) +
    (if i.val ∈ downNeighbors[j.val]?.getD [] then 1 else 0)
  by_cases ha : OMA.S_oeis_a263511.adjacent i.val j.val = true <;>
    by_cases hu : i.val ∈ upNeighbors[j.val]?.getD [] <;>
    by_cases hd : i.val ∈ downNeighbors[j.val]?.getD [] <;> simp_all

end A263511Cert

open scoped BigOperators

namespace A263511Cert

lemma toRangeSum (f : ℕ → ℚ) (n : ℕ) :
    (∑ j : Fin n, f j.val) = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simpa using congrArg (fun a => a + f n) ih

lemma foldSparseRow (f : ℕ → ℤ) (l : List ℕ) (hn : l.Nodup) :
    (∑ j ∈ l.toFinset, (f j : ℚ)) = ((l.foldr (fun k z => f k + z) 0 : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    simp [Finset.sum_insert, hj, ih hl]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma graph_row_support : ∀ i : Fin 171,
    let l := sparseNeighbors[i.val]?.getD []
    l.Nodup ∧ (Finset.range 171).filter (fun j => OMA.S_oeis_a263511.adjacent i.val j) = l.toFinset := by
  decide +kernel

lemma row_rule (x : Array ℤ) (i : Fin 171) :
    (OMA.S_oeis_a263511.adj 17).mulVec (fun k => ((x[k.val]?.getD 0 : ℤ) : ℚ)) i =
      (((sparseNeighbors[i.val]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 : ℤ) : ℚ) := by
  change (∑ j : Fin 171,
    (if OMA.S_oeis_a263511.adjacent i.val j.val then 1 else 0 : ℚ) *
      ((x[j.val]?.getD 0 : ℤ) : ℚ)) = _
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [toRangeSum (fun j => if OMA.S_oeis_a263511.adjacent i.val j then ((x[j]?.getD 0 : ℤ) : ℚ) else 0),
    ← Finset.sum_filter, (graph_row_support i).2]
  exact foldSparseRow (fun j => x[j]?.getD 0) _ (graph_row_support i).1

end A263511Cert

namespace A263511Cert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem force_column (M T : Matrix ι ι ℚ) (v a : ι)
    (hc : M * T = T * M) (ha : ∀ i, M i a = 0) (hv : T v a = 1)
    (hrest : ∀ k, k ≠ v → T k a ≠ 0 → ∀ i, M i k = 0) : ∀ i, M i v = 0 := by
  intro i
  have h := congrArg (fun X : Matrix ι ι ℚ => X i a) hc
  change (∑ k, M i k * T k a) = ∑ k, T i k * M k a at h
  rw [Finset.sum_eq_single v, hv, mul_one] at h
  · simpa [ha] using h
  · intro k _ hkv
    by_cases hka : T k a = 0
    · simp [hka]
    · simp [hrest k hkv hka i]
  · simp

/-- Each noninitial column is the sole destination of one lower-grade column
    under U or V after discarding already forced lower-grade destinations. -/
theorem eq_zero_of_corner_commuting (M U V : Matrix ι ι ℚ) (origin : ι) (grade : ι → ℕ)
    (hu : M * U = U * M) (hv : M * V = V * M) (hzero : ∀ i, M i origin = 0)
    (hstep : ∀ v, v ≠ origin → ∃ a, grade a < grade v ∧
      ((U v a = 1 ∧ ∀ k, k ≠ v → U k a ≠ 0 → grade k < grade v) ∨
       (V v a = 1 ∧ ∀ k, k ≠ v → V k a ≠ 0 → grade k < grade v))) : M = 0 := by
  have all : ∀ n : ℕ, ∀ v, grade v = n → ∀ i, M i v = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      by_cases he : v = origin
      · simpa [he] using hzero
      obtain ⟨a, ha, hs⟩ := hstep v he
      have hcol := ih (grade a) (hn ▸ ha) a rfl
      rcases hs with ⟨hone, hlow⟩ | ⟨hone, hlow⟩
      · exact force_column M U v a hu hcol hone
          (fun k hkv hk => ih (grade k) (hn ▸ hlow k hkv hk) k rfl)
      · exact force_column M V v a hv hcol hone
          (fun k hkv hk => ih (grade k) (hn ▸ hlow k hkv hk) k rfl)
  ext i v
  exact all (grade v) v rfl i


end A263511Cert

namespace A263511Cert

open Polynomial

theorem evalPoly_commute {B : Type*} [Ring B] [Algebra ℚ B] {A F : B}
    (h : Commute A F) (cs : List ℤ) : Commute (aeval A (evalPoly cs)) F := by
  induction cs with
  | nil => simpa [evalPoly] using Commute.zero_left F
  | cons c cs ih =>
    rw [aeval_evalPoly_cons]
    exact (Int.cast_commute c F).add_left (h.mul_left ih)

theorem commute_of_orientations {B : Type*} [Ring B] {A U V : B}
    (hs : A = U + V) (hc : U * V = V * U) : Commute A U ∧ Commute A V := by
  subst A
  have h : Commute U V := hc
  exact ⟨(Commute.refl U).add_left h.symm, h.add_left (Commute.refl V)⟩

end A263511Cert

namespace A263511Cert

open OMA.S_oeis_a263511

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem ca_nine : onCount 9 = 87 := by decide +kernel

theorem nonzero_annihilator : evalPoly coeffs ≠ 0 :=
  evalPoly_ne_zero_of_mem (v := 1) (by decide +kernel) (by decide)

theorem short_annihilator : coeffs.length - 1 = 85 := by decide +kernel

end A263511Cert

open A263511Cert OMA.S_oeis_a263511 Polynomial

theorem A263511Cert.disproof_from_corner (hcorner : (para sparseNeighbors 171 0 coeffs).all (· == 0) = true) : ¬ (type_of% @OMA.S_oeis_a263511.main) := by
  intro h
  let A : Matrix (Fin 171) (Fin 171) ℚ := adj 17
  have hsum : A = upMatrix + downMatrix := adj_decomposes
  have hA := commute_of_orientations hsum oriented_comm
  have hc : ∀ i : Fin 171, (aeval A (evalPoly coeffs)) i 0 = 0 := by
    intro i
    calc
      _ = (((para sparseNeighbors 171 0 coeffs)[i.val]?.getD 0 : ℤ) : ℚ) :=
        (para_apply A sparseNeighbors row_rule coeffs (0 : Fin 171) i).symm
      _ = 0 := by
        exact_mod_cast getD_zero_of_all hcorner i.val
  have hzero := eq_zero_of_corner_commuting (aeval A (evalPoly coeffs))
    upMatrix downMatrix 0 Fin.val (evalPoly_commute hA.1 coeffs).eq
    (evalPoly_commute hA.2 coeffs).eq hc grid_propagation
  have hb := minpoly_natDegree_le A coeffs nonzero_annihilator hzero
  rw [short_annihilator] at hb
  have hh : (minpoly ℚ A).natDegree = 87 := (h 9 (by decide)).trans ca_nine
  omega

namespace A263511Cert

def benchStep (neigh : Array (List Nat)) (N : Nat) (x : Array Int) (c : Int) (j : Nat) :
    Array Int :=
  ((List.range N).map (fun i => (neigh[i]?.getD []).foldr (fun k z => x[k]?.getD 0 + z) 0 +
      (if i=j then c else 0))).toArray

def benchPara (neigh : Array (List Nat)) (N : Nat) (j : Nat) : List Int → Array Int
  | [] => #[]
  | c :: cs => benchStep neigh N (benchPara neigh N j cs) c j

private def v0 : Array Int := #[]
private def v1 : Array Int := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h1 : benchStep sparseNeighbors 171 v0 (1) 0 = v1 := by decide +kernel
private def v2 : Array Int := #[-16,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h2 : benchStep sparseNeighbors 171 v1 (-16) 0 = v2 := by decide +kernel
private def v3 : Array Int := #[-117,-15,-15,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h3 : benchStep sparseNeighbors 171 v2 (-119) 0 = v3 := by decide +kernel
private def v4 : Array Int := #[2865,-129,-129,-13,-28,-13,1,3,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h4 : benchStep sparseNeighbors 171 v3 (2895) 0 = v4 := by decide +kernel
private def v5 : Array Int := #[5498,2695,2695,-153,-278,-153,-10,-37,-37,-10,1,4,6,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h5 : benchStep sparseNeighbors 171 v4 (5756) 0 = v5 := by decide +kernel
private def v6 : Array Int := #[-254685,7762,7762,2370,5010,2370,-185,-468,-468,-185,-6,-40,-66,-40,-6,1,5,10,10,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h6 : benchStep sparseNeighbors 171 v5 (-260075) 0 = v6 := by decide +kernel
private def v7 : Array Int := #[-106238,-239543,-239543,12119,19328,12119,1856,6621,6621,1856,-219,-710,-996,-710,-219,-1,-35,-91,-91,-35,-1,1,6,15,20,15,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h7 : benchStep sparseNeighbors 171 v6 (-121762) 0 = v7 := by decide +kernel
private def v8 : Array Int := #[14941736,-314334,-314334,-211738,-441606,-211738,17811,38218,38218,17811,1110,7136,11640,7136,1110,-247,-1000,-1797,-1797,-1000,-247,5,-20,-100,-152,-100,-20,5,1,7,21,35,35,21,7,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h8 : benchStep sparseNeighbors 171 v7 (15420822) 0 = v8 := by decide +kernel
private def v9 : Array Int := #[-229413,13974058,13974058,-699911,-975708,-699911,-165274,-578539,-578539,-165274,23700,65982,87114,65982,23700,95,6082,15727,15727,6082,95,-259,-1314,-2913,-3724,-2913,-1314,-259,12,7,-78,-196,-196,-78,7,12,1,8,28,56,70,56,28,8,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h9 : benchStep sparseNeighbors 171 v8 (399255) 0 = v9 := by decide +kernel
private def v10 : Array Int := #[-646402742,12069026,12069026,12254537,25391216,12254537,-1188768,-2266336,-2266336,-1188768,-93115,-611190,-993660,-611190,-93115,28209,101277,168268,168268,101277,28209,-1200,2934,16497,25236,16497,2934,-1200,-243,-1603,-4332,-6785,-6785,-4332,-1603,-243,20,48,-7,-176,-280,-176,-7,48,20,1,9,36,84,126,126,84,36,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h10 : benchStep sparseNeighbors 171 v9 (-674350858) 0 = v10 := by decide +kernel
private def v11 : Array Int := #[-22603752,-596687963,-596687963,34005138,44114454,34005138,9283896,32585799,32585799,9283896,-1670472,-4272334,-5418516,-4272334,-1670472,9896,-488397,-1293572,-1293572,-488397,9896,29297,138848,286598,355960,286598,138848,29297,-2735,-2800,10860,30160,30160,10860,-2800,-2735,-185,-1788,-5943,-11194,-13670,-11194,-5943,-1788,-185,29,105,134,-21,-246,-246,-21,134,105,29,1,10,45,120,210,252,210,120,45,10,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h11 : benchStep sparseNeighbors 171 v10 (-46741804) 0 = v11 := by decide +kernel
private def v12 : Array Int := #[21764605559,-541172123,-541172123,-510703814,-1060194052,-510703814,60648131,110298437,110298437,60648131,4533061,32998738,54039786,32998738,4533061,-1990724,-6801036,-10830261,-10830261,-6801036,-1990724,143209,-154546,-1246141,-1953628,-1246141,-154546,143209,24524,168539,435669,658714,658714,435669,168539,24524,-4389,-11424,-4809,21140,37440,21140,-4809,-11424,-4389,-69,-1755,-7482,-16919,-24669,-24669,-16919,-7482,-1755,-69,39,180,369,368,105,-72,105,368,369,180,39,1,11,55,165,330,462,462,330,165,55,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h12 : benchStep sparseNeighbors 171 v11 (22957981485) 0 = v12 := by decide +kernel
private def v13 : Array Int := #[7567658019,19652535570,19652535570,-1430419607,-1883155000,-1430419607,-362873578,-1312912774,-1312912774,-362873578,84855109,211888118,264933828,211888118,84855109,-2279312,23310127,66207458,66207458,23310127,-2279312,-1952207,-9290484,-18645088,-22835376,-18645088,-9290484,-1952207,295935,432623,-557103,-2046806,-2046806,-557103,432623,295935,11276,174628,589523,1085426,1310370,1085426,589523,174628,11276,-5925,-22815,-34170,-15347,17025,17025,-15347,-34170,-22815,-5925,123,-1350,-8469,-23432,-40500,-48204,-40500,-23432,-8469,-1350,123,50,275,725,1122,1100,825,825,1100,1122,725,275,50,1,12,66,220,495,792,924,792,495,220,66,12,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h13 : benchStep sparseNeighbors 171 v12 (8650002265) 0 = v13 := by decide +kernel
private def v14 : Array Int := #[-586063641990,23906618982,23906618982,16093594218,33818406378,16093594218,-2446589154,-4512539013,-4512539013,-2446589154,-129954645,-1236479830,-2069634396,-1236479830,-129954645,96922545,332735801,524859067,524859067,332735801,96922545,-10841238,309040,54787816,91031128,54787816,309040,-10841238,-1333680,-10739708,-27874806,-41688577,-41688577,-27874806,-10739708,-1333680,441823,1272372,1086057,-702338,-1888710,-702338,1086057,1272372,441823,-12766,135990,694088,1593872,2308770,2308770,1593872,694088,135990,-12766,-6950,-36086,-79920,-96264,-68033,-45300,-68033,-96264,-79920,-36086,-6950,411,-374,-8136,-29361,-60698,-85063,-85063,-60698,-29361,-8136,-374,411,62,392,1232,2408,3234,3344,3234,3344,3234,2408,1232,392,62,1,13,78,286,715,1287,1716,1716,1287,715,286,78,13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h14 : benchStep sparseNeighbors 171 v13 (-625368713130) 0 = v14 := by decide +kernel
private def v15 : Array Int := #[-477329517041,-512245022412,-512245022412,50765897193,70975348374,50765897193,10214620730,39646758203,39646758203,10214620730,-3253410638,-8301122340,-10448319552,-8301122340,-3253410638,192248958,-689556007,-2302700414,-2302700414,-689556007,192248958,85158197,434990410,879371653,1075916612,879371653,434990410,85158197,-19866751,-37382255,3052290,73664513,73664513,3052290,-37382255,-19866751,61916,-9715430,-35756520,-66463394,-80164290,-66463394,-35756520,-9715430,61916,534777,2279511,3912107,3222280,1198261,1198261,3222280,3912107,2279511,534777,-48815,27844,660231,2049948,3615317,4311348,3615317,2049948,660231,27844,-48815,-6870,-49137,-142101,-239376,-272143,-252516,-252516,-272143,-239376,-142101,-49137,-6870,817,1422,-5346,-32030,-82305,-136290,-160006,-136290,-82305,-32030,-5346,1422,817,75,533,1923,4433,7215,9009,9581,9581,9009,7215,4433,1923,533,75,1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h15 : benchStep sparseNeighbors 171 v14 (-525142755005) 0 = v15 := by decide +kernel
private def v16 : Array Int := #[12772308639779,-867833293886,-867833293886,-391408295105,-843664734032,-391408295105,78858122418,152853182608,152853182608,78858122418,1416191341,33167392322,58085870898,33167392322,1416191341,-3422818038,-12350622371,-19786410048,-19786410048,-12350622371,-3422818038,569990362,432892836,-1404632596,-2699328496,-1404632596,432892836,569990362,38122428,457862196,1248424407,1885377384,1885377384,1248424407,457862196,38122428,-26767893,-86751992,-103374402,-34783466,16798760,-34783466,-103374402,-86751992,-26767893,2320456,-4518555,-37259980,-91444281,-134280478,-134280478,-91444281,-37259980,-4518555,2320456,506614,3234466,7887933,10898416,10257178,9122124,10257178,10898416,7887933,3234466,506614,-95713,-173866,362186,2181600,4954778,7105710,7105710,4954778,2181600,362186,-173866,-95713,-4840,-58080,-215490,-457480,-663615,-748380,-758450,-748380,-663615,-457480,-215490,-58080,-4840,1365,4342,1497,-26873,-97890,-196794,-271271,-271271,-196794,-97890,-26873,1497,4342,1365,89,700,2834,7448,14014,20228,24024,25168,24024,20228,14014,7448,2834,700,89,1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455,105,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h16 : benchStep sparseNeighbors 171 v15 (13796798684603) 0 = v16 := by decide +kernel
private def v17 : Array Int := #[17689416671740,10669402316756,10669402316756,-1479786722892,-2212776812766,-1479786722892,-203971528834,-912108460891,-912108460891,-203971528834,96252074331,259076334846,332468329764,259076334846,96252074331,-9931547832,10402615817,55012269709,55012269709,10402615817,-9931547832,-2493940578,-14901796040,-31269666288,-38611330520,-31269666288,-14901796040,-2493940578,914332673,2099303639,1233341952,-988144007,-988144007,1233341952,2099303639,914332673,-50827663,324063794,1456046884,2821501390,3432626880,2821501390,1456046884,324063794,-50827663,-27545368,-137337010,-267302881,-288542732,-224330163,-224330163,-288542732,-267302881,-137337010,-27545368,5285343,6384768,-25101867,-103422772,-193643731,-233835180,-193643731,-103422772,-25101867,6384768,5285343,269828,3733983,12457163,22982218,29030909,29932960,29932960,29030909,22982218,12457163,3733983,269828,-148086,-484070,-352616,1539918,5635834,10170358,12172118,10170358,5635834,1539918,-352616,-484070,-148086,291,-56524,-285819,-747901,-1310520,-1736904,-1925703,-1925703,-1736904,-1310520,-747901,-285819,-56524,291,2081,8750,14547,-6708,-92719,-248638,-411229,-481624,-411229,-248638,-92719,-6708,14547,8750,2081,104,895,4004,11752,24920,40612,53690,60632,60632,53690,40612,24920,11752,4004,895,104,1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820,560,120,16,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h17 : benchStep sparseNeighbors 171 v16 (19425083259512) 0 = v17 := by decide +kernel
private def v18 : Array Int := #[-225581510613125,24666255452838,24666255452838,7340545514265,16555014265946,7340545514265,-2036566774606,-4217098860773,-4217098860773,-2036566774606,55575873997,-621944700104,-1196039712672,-621944700104,55575873997,89258953530,354237668726,587078553328,587078553328,354237668726,89258953530,-21819707560,-29959893290,12146956911,45508918828,12146956911,-29959893290,-21819707560,-121400808,-13467951315,-40782754422,-63381670593,-63381670593,-40782754422,-13467951315,-121400808,1073514089,4014215642,5922365162,4620998814,3218054440,4620998814,5922365162,4014215642,1073514089,-176494562,-40329217,1225706297,3488848727,5313776464,5313776464,3488848727,1225706297,-40329217,-176494562,-17156789,-168507756,-466238514,-722578084,-791166978,-776081868,-791166978,-722578084,-466238514,-168507756,-17156789,8387170,23560416,9186404,-79860815,-228345133,-346172566,-346172566,-228345133,-79860815,9186404,23560416,8387170,-270475,3160766,16213274,38664178,60675979,73109214,76355230,73109214,60675979,38664178,16213274,3160766,-270475,-193779,-894387,-1633272,-508464,4349590,11910102,17787016,17787016,11910102,4349590,-508464,-1633272,-894387,-193779,10040,-34706,-324545,-1075220,-2248235,-3457070,-4278547,-4552600,-4278547,-3457070,-2248235,-1075220,-324545,-34706,10040,2993,15075,36624,39143,-40875,-250371,-539175,-754221,-754221,-539175,-250371,-40875,39143,36624,15075,2993,120,1120,5475,17696,41600,75360,110110,135200,144144,135200,110110,75360,41600,17696,5475,1120,120,1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188,2380,680,136,17,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h18 : benchStep sparseNeighbors 171 v17 (-246920315246637) 0 = v18 := by decide +kernel
private def v19 : Array Int := #[-464021133855104,-177019695380076,-177019695380076,34967604083405,55579404212660,34967604083405,2557077827385,15823909732056,15823909732056,2557077827385,-2215014852454,-6452813252000,-8503930015098,-6452813252000,-2215014852454,358033941873,92155744372,-819012314983,-819012314983,92155744372,358033941873,45709708117,379573165870,852700822577,1071687679292,852700822577,379573165870,45709708117,-30199929144,-82747175276,-84119194311,-38669496022,-38669496022,-84119194311,-82747175276,-30199929144,3675991055,-5408095792,-40900936257,-86221380222,-106893790630,-86221380222,-40900936257,-5408095792,3675991055,847520327,5502195196,12196283716,15569101675,15074429599,15074429599,15569101675,12196283716,5502195196,847520327,-313054732,-667472262,223616829,3148943584,6729447540,8352873840,6729447540,3148943584,223616829,-667472262,-313054732,9293918,-148716931,-636169217,-1308635170,-1805993250,-1992302101,-1992302101,-1805993250,-1308635170,-636169217,-148716931,9293918,10459770,45362726,72430028,10055968,-180172864,-407789372,-510552672,-407789372,-180172864,10055968,72430028,45362726,10459770,-1189528,703989,16571424,54270315,105036490,148186182,170330415,170330415,148186182,105036490,54270315,16571424,703989,-1189528,-210417,-1350972,-3561818,-4716248,-982410,8943364,20394052,25508496,20394052,8943364,-982410,-4716248,-3561818,-1350972,-210417,26355,21546,-281862,-1344720,-3417723,-6099885,-8494899,-9845199,-9845199,-8494899,-6099885,-3417723,-1344720,-281862,21546,26355,4131,23816,71331,125902,99892,-120972,-547162,-995384,-1189422,-995384,-547162,-120972,99892,125902,71331,23816,4131,137,1377,7292,25687,66164,131716,211106,281996,323102,323102,281996,211106,131716,66164,25687,7292,1377,137]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h19 : benchStep sparseNeighbors 171 v18 (-513353644760780) 0 = v19 := by decide +kernel
private def v20 : Array Int := #[3199252849066326,-550493820939115,-550493820939115,-103059303607975,-252456363129230,-103059303607975,42123685711007,93971252588408,93971252588408,42123685711007,-3445545738370,6935186121278,17104168330146,6935186121278,-3445545738370,-1697576234095,-7896532489117,-13759211335840,-13759211335840,-7896532489117,-1697576234095,624660003323,1181733847352,601615584218,-9961976856,601615584218,1181733847352,624660003323,-38769571896,264654718483,983735000670,1608484640684,1608484640684,983735000670,264654718483,-38769571896,-29258309413,-132473570710,-230730460210,-239939885946,-219632893290,-239939885946,-230730460210,-132473570710,-29258309413,8197659257,10867843873,-21865174765,-89973212040,-147389318198,-147389318198,-89973212040,-21865174765,10867843873,8197659257,40625052,5475391472,18235145847,31603821340,38347053347,39623150076,38347053347,31603821340,18235145847,5475391472,40625052,-405949167,-1489609539,-1818721538,760281050,5989491617,10365683985,10365683985,5989491617,760281050,-1818721538,-1489609539,-405949167,54171105,-39257802,-658625715,-1893240418,-3259139152,-4170504290,-4459522116,-4170504290,-3259139152,-1893240418,-658625715,-39257802,54171105,9602370,66291602,164488992,198395252,40300555,-283257915,-553922899,-553922899,-283257915,40300555,198395252,164488992,66291602,9602370,-2492599,-4518090,9581611,61535068,154016313,258039530,334628359,361758536,334628359,258039530,154016313,61535068,9581611,-4518090,-2492599,-160924,-1721749,-6038731,-11751857,-13164343,-4619802,11849786,25377644,25377644,11849786,-4619802,-13164343,-11751857,-6038731,-1721749,-160924,51685,132032,-77619,-1363508,-4559633,-9622056,-15218038,-19471584,-21034962,-19471584,-15218038,-9622056,-4559633,-1363508,-77619,132032,51685,5508,35376,122211,270689,383197,256190,-254422,-1008338,-1579708,-1579708,-1008338,-254422,256190,383197,270689,122211,35376,5508]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h20 : benchStep sparseNeighbors 171 v19 (3553292239826478) 0 = v20 := by decide +kernel
private def v21 : Array Int := #[9244835862934914,2293243361390006,2293243361390006,-666855245768930,-1119163743917364,-666855245768930,-5598410636659,-195381373986366,-195381373986366,-5598410636659,39464763109073,128097817066234,174294454747692,128097817066234,39464763109073,-9535684376812,-10183797755457,2975264233829,2975264233829,-10183797755457,-9535684376812,-289957240156,-7119443416518,-17891752313107,-23098222221876,-17891752313107,-7119443416518,-289957240156,727582841683,2388155248529,3185818444581,2724300469480,2724300469480,3185818444581,2388155248529,727582841683,-152177639476,-45100953928,764137875692,1904493757616,2442310873080,1904493757616,764137875692,-45100953928,-152177639476,-12874449016,-151688858312,-392470431900,-569973964432,-618965106051,-618965106051,-569973964432,-392470431900,-151688858312,-12874449016,11777492023,34032942952,25023441432,-48506414944,-149780383220,-197353161732,-149780383220,-48506414944,25023441432,34032942952,11777492023,-1434071184,2593462302,20429342697,48857357696,73647196280,85695352619,85695352619,73647196280,48857357696,20429342697,2593462302,-1434071184,-369312997,-2269232722,-4877945053,-4737509548,443070599,7799333520,11282513592,7799333520,443070599,-4737509548,-4877945053,-2269232722,-369312997,113452018,194068186,-362079984,-2131525205,-4825186390,-7350597897,-8770820325,-8770820325,-7350597897,-4825186390,-2131525205,-362079984,194068186,113452018,3201607,75222504,270006984,501565968,540486260,252917296,-180155318,-387833792,-180155318,252917296,540486260,501565968,270006984,75222504,3201607,-4030631,-13155931,-9851212,45990464,184998033,385901192,578736109,693107779,693107779,578736109,385901192,184998033,45990464,-9851212,-13155931,-4030631,11992,-1751020,-8599056,-21773954,-35262377,-37560048,-23126416,-1613616,8652704,-1613616,-23126416,-37560048,-35262377,-21773954,-8599056,-1751020,11992,87061,311436,360478,-935719,-5396262,-14052914,-25592242,-36523752,-43094592,-43094592,-36523752,-25592242,-14052914,-5396262,-935719,360478,311436,87061]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h21 : benchStep sparseNeighbors 171 v20 (10345823504813144) 0 = v21 := by decide +kernel
private def v22 : Array Int := #[-35492766225283548,9752060234638626,9752060234638626,973099832849617,2862013483269420,973099832849617,-694674039579989,-1684606502495393,-1684606502495393,-694674039579989,102779924297306,5570899712112,-128616585372606,5570899712112,102779924297306,21871564696942,135990964302699,254193763757315,254193763757315,135990964302699,21871564696942,-13539389703118,-32327217992422,-31516080245961,-24384375219596,-31516080245961,-32327217992422,-13539389703118,1900919414969,-2776962448646,-17230108378308,-30733050990226,-30733050990226,-17230108378308,-2776962448646,1900919414969,517918580427,3183539036216,6470922100466,7927628592350,8019658242090,7927628592350,6470922100466,3183539036216,517918580427,-258056062813,-543567089936,-26108874492,1458909297193,2810732015261,2810732015261,1458909297193,-26108874492,-543567089936,-258056062813,22317885054,-104739568874,-489346061811,-964696784144,-1275456098260,-1366100273304,-1275456098260,-964696784144,-489346061811,-104739568874,22317885054,11732408606,57658528713,100891749781,66299126516,-55491683730,-168709148941,-168709148941,-55491683730,66299126516,100891749781,57658528713,11732408606,-3395783702,-4255878730,13522457540,57895114344,113390593661,154946714868,169447731628,154946714868,113390593661,57895114344,13522457540,-4255878730,-3395783702,-96820700,-2541944197,-8313061842,-13760668747,-12983158495,-5280840618,2392439780,2392439780,-5280840618,-12983158495,-13760668747,-8313061842,-2541944197,-96820700,171487960,557721652,444915926,-1452123448,-5631329106,-10850816044,-14984490830,-16515735728,-14984490830,-10850816044,-5631329106,-1452123448,444915926,557721652,171487960,-11693352,54192192,347691011,889683442,1401121459,1496451234,1127030917,710893866,710893866,1127030917,1496451234,1401121459,889683442,347691011,54192192,-11693352,-5383154,-25101712,-47107358,-14054162,152205319,472865276,863347643,1177751832,1296799142,1177751832,863347643,472865276,152205319,-14054162,-47107358,-25101712,-5383154,323428,-1291489,-10974359,-35408794,-72024964,-103810929,-111263130,-93426866,-72579256,-72579256,-93426866,-111263130,-103810929,-72024964,-35408794,-10974359,-1291489,323428]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h22 : benchStep sparseNeighbors 171 v21 (-40079252948063560) 0 = v22 := by decide +kernel
private def v23 : Array Int := #[-144551149279915243,-21905592674525885,-21905592674525885,10234793175832664,18081107129985700,10234793175832664,-603155845636358,1332787088383161,1332787088383161,-603155845636358,-531240610868236,-2014932475090668,-2849683678051932,-2014932475090668,-531240610868236,192904280904465,320572854225292,211238586933963,211238586933963,320572854225292,192904280904465,-11331696329157,92799988223608,285509975479462,383889265042256,285509975479462,92799988223608,-11331696329157,-12614894535121,-51541335522197,-82954760984439,-87916327999651,-87916327999651,-82954760984439,-51541335522197,-12614894535121,4282835298436,5543121682788,-7463102775687,-29202937713524,-39989380765230,-29202937713524,-7463102775687,5543121682788,4282835298436,-108070193329,2823207048653,9115760497984,14943020951181,17575371775330,17575371775330,14943020951181,9115760497984,2823207048653,-108070193329,-293404694368,-1110101051012,-1471921441149,-321194294584,1714643422335,2733133536120,1714643422335,-321194294584,-1471921441149,-1110101051012,-293404694368,72324751335,39469053377,-398710403572,-1237357071899,-2074225596300,-2541362757739,-2541362757739,-2074225596300,-1237357071899,-398710403572,39469053377,72324751335,4837764979,68662605118,190115783519,267360100256,205385272885,55749091780,-22739988586,55749091780,205385272885,267360100256,190115783519,68662605118,4837764979,-5208518287,-15058907396,-8043241656,43037898993,135762053490,231911282940,290005819100,290005819100,231911282940,135762053490,43037898993,-8043241656,-15058907396,-5208518287,503399792,-1620477808,-10512033382,-24969338868,-36149194041,-36256336898,-28417027827,-23762314368,-28417027827,-36256336898,-36149194041,-24969338868,-10512033382,-1620477808,503399792,195195286,992998201,1885351692,879756105,-4072247283,-12617779855,-21586862299,-27187750801,-27187750801,-21586862299,-12617779855,-4072247283,879756105,1885351692,992998201,195195286,-37763125,-22257520,316344176,1235038656,2573780122,3698051596,4069409263,3832065446,3632132884,3832065446,4069409263,3698051596,2573780122,1235038656,316344176,-22257520,-37763125,-6674643,-41135797,-108909353,-144160843,-1068566,441782501,1138975124,1857257089,2308544852,2308544852,1857257089,1138975124,441782501,-1068566,-144160843,-108909353,-41135797,-6674643]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h23 : benchStep sparseNeighbors 171 v22 (-164055269749192495) 0 = v23 := by decide +kernel
private def v24 : Array Int := #[287302815584664590,-138140841648622764,-138140841648622764,-3094854301793382,-20676024820620120,-3094854301793382,9021407178256921,24180915395422567,24180915395422567,9021407178256921,-2104611185597269,-2119481605014110,-941813599547088,-2119481605014110,-2104611185597269,-129199464748493,-1763720254417406,-3663405471461627,-3663405471461627,-1763720254417406,-129199464748493,221548039070755,653159317773426,837629605441029,817664468827548,837629605441029,653159317773426,221548039070755,-53047074870130,-16021344718008,202186259692011,429335833058874,429335833058874,202186259692011,-16021344718008,-53047074870130,-4356635997009,-55397529987932,-134097131088207,-185805179798496,-199087787875690,-185805179798496,-134097131088207,-55397529987932,-4356635997009,5702536601709,16251624793718,14053131171202,-8581459088146,-32226148793788,-32226148793788,-8581459088146,14053131171202,16251624793718,5702536601709,-1106377439629,590569369612,8871604725570,20989920762152,30314743614008,33497304879852,30314743614008,20989920762152,8871604725570,590569369612,-1106377439629,-180435270894,-1471113008980,-3322434626908,-3793306362464,-2124136337222,-134802292390,-134802292390,-2124136337222,-3793306362464,-3322434626908,-1471113008980,-180435270894,120719930770,283645204158,11776012516,-1061766466584,-2620800139733,-3911025967700,-4391215693718,-3911025967700,-2620800139733,-1061766466584,11776012516,283645204158,120719930770,-11338220433,48116098964,251276007984,524076162700,675289024135,622228872530,502746863039,502746863039,622228872530,675289024135,524076162700,251276007984,48116098964,-11338220433,-5640802608,-27397709380,-46926857931,-14859061264,100884249579,268902472408,413123837674,468802080944,413123837674,268902472408,100884249579,-14859061264,-46926857931,-27397709380,-5640802608,1436377348,1257555618,-8708374052,-33859449063,-66584724941,-90297179662,-96577420672,-93489756965,-93489756965,-96577420672,-90297179662,-66584724941,-33859449063,-8708374052,1257555618,1436377348,125127326,1316729388,3838060833,5510002686,2181313009,-8466080128,-23678292899,-36907269012,-42094281006,-36907269012,-23678292899,-8466080128,2181313009,5510002686,3838060833,1316729388,125127326,-78898922,-175604641,108790016,1441404913,4106440436,7409738276,10066500449,11348994685,11630000271,11630000271,11348994685,10066500449,7409738276,4106440436,1441404913,108790016,-175604641,-78898922]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h24 : benchStep sparseNeighbors 171 v23 (331114000933716360) 0 = v24 := by decide +kernel
private def v25 : Array Int := #[1800027219213524777,125391094813628324,125391094813628324,-125614543895563396,-234109561109987158,-125614543895563396,16861968303017806,6370148246704788,6370148246704788,16861968303017806,5009005854076912,24728772062656098,36796056637893660,24728772062656098,5009005854076912,-2993624083170494,-6525908803607044,-6833126856171654,-6833126856171654,-6525908803607044,-2993624083170494,454891433436795,-647577159680112,-3324779846527174,-4792880065923448,-3324779846527174,-647577159680112,454891433436795,145772528367806,834351880589923,1584201100668618,1901923199345276,1901923199345276,1584201100668618,834351880589923,145772528367806,-86490443462635,-177217430708434,-49566122729369,257529565905054,422609008933180,257529565905054,-49566122729369,-177217430708434,-86490443462635,11379180726692,-30536324116848,-151962969882845,-286770664133129,-361888527062260,-361888527062260,-286770664133129,-151962969882845,-30536324116848,11379180726692,4641557691447,24925841045480,44769505107312,38740577722948,11420679130458,-4092414944340,11420679130458,38740577722948,44769505107312,24925841045480,4641557691447,-2173125313681,-3723256751145,3147764269670,20732387917275,40844729613873,53250868202830,53250868202830,40844729613873,20732387917275,3147764269670,-3723256751145,-2173125313681,139987811795,-1219660229640,-4796316727630,-8525399929754,-9592717237305,-8145978727494,-7086162794102,-8145978727494,-9592717237305,-8525399929754,-4796316727630,-1219660229640,139987811795,135797517746,569978355168,805827559143,-37400233634,-2166474849100,-4671763910177,-6295340007231,-6295340007231,-4671763910177,-2166474849100,-37400233634,805827559143,569978355168,135797517746,-36041996847,-23240600442,214567513189,728865388328,1296526693376,1624651383584,1672613111284,1644761887496,1672613111284,1624651383584,1296526693376,728865388328,214567513189,-23240600442,-36041996847,-2941390276,-35155718471,-97578397237,-129387702493,-44416207529,174480203347,437653811544,612857190963,612857190963,437653811544,174480203347,-44416207529,-129387702493,-97578397237,-35155718471,-2941390276,2498603173,6590306500,926108569,-31000603924,-91884072734,-160902645768,-210832454340,-232860756586,-237534051412,-232860756586,-210832454340,-160902645768,-91884072734,-31000603924,926108569,6590306500,2498603173,-50477315,1471747808,6420590493,13563293971,16542458884,7888173766,-13385640066,-38889061191,-56022555062,-56022555062,-38889061191,-13385640066,7888173766,16542458884,13563293971,6420590493,1471747808,-50477315]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h25 : benchStep sparseNeighbors 171 v24 (2076308902510770305) 0 = v25 := by decide +kernel
private def v26 : Array Int := #[-1293154371057270689,1565694209021602547,1565694209021602547,-85486349746636240,12293398329539432,-85486349746636240,-89506617732125598,-274967159755278202,-274967159755278202,-89506617732125598,32071207478896366,51678143381914468,48531586906378464,51678143381914468,32071207478896366,-1709588675773449,15938669971183576,40048133128320438,40048133128320438,15938669971183576,-1709588675773449,-2661076833892877,-9970868318609376,-15313368585368364,-16511967006707104,-15313368585368364,-9970868318609376,-2661076833892877,1025535439855649,1310504349355304,-1028118483096402,-3951397037598494,-3951397037598494,-1028118483096402,1310504349355304,1025535439855649,-50602045730784,661568548766032,2060131482439187,3210507995022316,3595128476376140,3210507995022316,2060131482439187,661568548766032,-50602045730784,-87459368842556,-334596317174430,-460580458857520,-255726796916014,38807647828963,38807647828963,-255726796916014,-460580458857520,-334596317174430,-87459368842556,30408639707346,29678426927128,-94952723044320,-320966332247056,-519915430600078,-594433959457944,-519915430600078,-320966332247056,-94952723044320,29678426927128,30408639707346,-161371477543,24526060735646,73382760661538,109384459546744,106405817008712,86191720481225,86191720481225,106405817008712,109384459546744,73382760661538,24526060735646,-161371477543,-2687009670407,-9176905066350,-9552125315360,7287243139276,38067500114623,66449613867888,77619098936210,66449613867888,38067500114623,7287243139276,-9552125315360,-9176905066350,-2687009670407,650683569674,53279571791,-4539965934219,-12656971865637,-19906103233910,-22903246326262,-22881870440224,-22881870440224,-22903246326262,-19906103233910,-12656971865637,-4539965934219,53279571791,650683569674,74459808557,751567273548,1854464602467,2105717622052,279705684996,-3256964939726,-6647179643821,-8019739409968,-6647179643821,-3256964939726,279705684996,2105717622052,1854464602467,751567273548,74459808557,-62108805645,-152285969733,-3291003572,678553620093,1817697864056,2942680580867,3640908678252,3897491193289,3897491193289,3640908678252,2942680580867,1817697864056,678553620093,-3291003572,-152285969733,-62108805645,5070186717,-26780058704,-137160528668,-287818311040,-341276527064,-178149997556,166095911280,507232880502,647947758630,507232880502,166095911280,-178149997556,-341276527064,-287818311040,-137160528668,-26780058704,5070186717,3970350981,15459022851,22551456848,-7111445978,-101433208921,-249629899684,-402735987533,-513101406054,-565306424251,-565306424251,-513101406054,-402735987533,-249629899684,-101433208921,-7111445978,22551456848,15459022851,3970350981]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h26 : benchStep sparseNeighbors 171 v25 (-1543936560684527337) 0 = v26 := by decide +kernel
private def v27 : Array Int := #[-17894930925967698089,199346886547235050,199346886547235050,1213513829863738179,2410481399039376210,1213513829863738179,-276704158641103608,-337456998616207676,-337456998616207676,-276704158641103608,-23599393054801003,-227884180002624956,-366481766490086592,-227884180002624956,-23599393054801003,35377932297577689,96803658409380083,124371197795721478,124371197795721478,96803658409380083,35377932297577689,-9344417205171872,-3462978257592212,24524452253492638,41566735010707160,24524452253492638,-3462978257592212,-9344417205171872,-739605981502325,-9912828164537787,-22654490114759427,-29999214641371908,-29999214641371908,-22654490114759427,-9912828164537787,-739605981502325,1265048302604695,3550392449887406,3438155154273716,458825289033380,-1404162789494430,458825289033380,3438155154273716,3550392449887406,1265048302604695,-325111296270740,-2347620782020,1715457861823399,4007984903585812,5474367932253383,5474367932253383,4007984903585812,1715457861823399,-2347620782020,-325111296270740,-33416252657325,-388690947956776,-903697461143596,-1115385132862476,-939721903302114,-789832124579780,-939721903302114,-1115385132862476,-903697461143596,-388690947956776,-33416252657325,43070785706235,114579425436759,66371341989114,-190775734367227,-540788468836654,-777683139763987,-777683139763987,-540788468836654,-190775734367227,66371341989114,114579425436759,43070785706235,-8634313402428,7638867909908,78822221670254,178719519907998,246717784002448,262499019774284,259518927817778,262499019774284,246717784002448,178719519907998,78822221670254,7638867909908,-8634313402428,-1807703016511,-13147165225287,-27372540451037,-24325528037165,6817265807270,51824995724830,83616676983823,83616676983823,51824995724830,6817265807270,-24325528037165,-27372540451037,-13147165225287,-1807703016511,1187856067844,2477310579184,-954138850307,-12566516028244,-28953943972298,-42593234259878,-49523421244639,-51263117781512,-49523421244639,-42593234259878,-28953943972298,-12566516028244,-954138850307,2477310579184,1187856067844,-99536033163,596686685516,2707320686667,5145494246899,5487230983388,2469293201302,-2390644017609,-5973338543116,-5973338543116,-2390644017609,2469293201302,5487230983388,5145494246899,2707320686667,596686685516,-99536033163,-69459490517,-308474637630,-454735332179,88280905890,1679220066948,3932831941922,5996834748478,7274035711146,7678835299080,7274035711146,5996834748478,3932831941922,1679220066948,88280905890,-454735332179,-308474637630,-69459490517,20529209568,4811935842,-155593010499,-503860591781,-885836183766,-1023595721074,-774785392014,-294713620002,76772808827,76772808827,-294713620002,-774785392014,-1023595721074,-885836183766,-503860591781,-155593010499,4811935842,20529209568]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h27 : benchStep sparseNeighbors 171 v26 (-21026319344010903183) 0 = v27 := by decide +kernel
private def v28 : Array Int := #[-4769393152124930167,-14071588810517348650,-14071588810517348650,1995667128329299976,2150807435589531106,1995667128329299976,624573258190104544,2415468125153091557,2415468125153091557,624573258190104544,-372406747936770792,-783067460597097318,-881939961646222308,-783067460597097318,-372406747936770792,60396869891814996,-70672968968226366,-307099903023410189,-307099903023410189,-70672968968226366,60396869891814996,21262519893945365,114794307475981324,206624908202085174,237792870815684416,206624908202085174,114794307475981324,21262519893945365,-14441804617217558,-29212943954864714,-14953588366702173,12492145007607413,12492145007607413,-14953588366702173,-29212943954864714,-14441804617217558,2483327551332321,-4236120448120322,-22834657774967217,-41137359555512854,-48132042840170290,-41137359555512854,-22834657774967217,-4236120448120322,2483327551332321,840593481208574,4913398908944388,8975102292958842,9031699201219288,6807461307496251,6807461307496251,9031699201219288,8975102292958842,4913398908944388,840593481208574,-556152033084522,-1083621863427808,84629767844014,3148459197759620,6258663969796298,7513925778374564,6258663969796298,3148459197759620,84629767844014,-1083621863427808,-556152033084522,80167727286914,-226203983338590,-1111042976452588,-2068062416943166,-2514349106519072,-2526007688890473,-2526007688890473,-2514349106519072,-2068062416943166,-1111042976452588,-226203983338590,80167727286914,35754785374345,187318413734496,315611086755577,183627351064694,-231703401989499,-676793224071762,-863134886011760,-676793224071762,-231703401989499,183627351064694,315611086755577,187318413734496,35754785374345,-18116311980687,-28652517231191,35467741439159,195466006933943,381389593365935,507534091063308,556673081274564,556673081274564,507534091063308,381389593365935,195466006933943,35467741439159,-28652517231191,-18116311980687,1166758215026,-11417143652078,-42756096191818,-70973426080520,-64711488333327,-19756454501144,33221338106538,56239834392136,33221338106538,-19756454501144,-64711488333327,-70973426080520,-42756096191818,-11417143652078,1166758215026,1406608625213,5509741330723,6898898235003,-3558602235658,-28293620543471,-58520924575997,-82349830386707,-94197650576650,-94197650576650,-82349830386707,-58520924575997,-28293620543471,-3558602235658,6898898235003,5509741330723,1406608625213,-382669525383,-177825245000,2424360038163,7687602892788,12744406173259,13834197887028,10216017824745,5093746675658,2754939953714,5093746675658,10216017824745,13834197887028,12744406173259,7687602892788,2424360038163,-177825245000,-382669525383,-64647554675,-512997929078,-1262258625748,-1407883620554,240044659983,3951430433090,8611357349324,12572857876437,14734930199051,14734930199051,12572857876437,8611357349324,3951430433090,240044659983,-1407883620554,-1262258625748,-512997929078,-64647554675]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h28 : benchStep sparseNeighbors 171 v27 (-5168086925219400267) 0 = v28 := by decide +kernel
private def v29 : Array Int := #[140569074402159016850,-14694507398723447735,-14694507398723447735,-8880739991584621443,-19320907114069914234,-8880739991584621443,3255661044948523423,5521508525018707557,5521508525018707557,3255661044948523423,-168770301483404144,1407921801768566446,2650601523065168100,1407921801768566446,-168770301483404144,-307022889535070469,-1080758025987396805,-1598362515217186591,-1598362515217186591,-1080758025987396805,-307022889535070469,131536428795714048,173444796698052282,-27647137059065575,-175965699627435204,-27647137059065575,173444796698052282,131536428795714048,-9703216957707350,79590656162919419,240726399400329126,352686933262991686,352686933262991686,240726399400329126,79590656162919419,-9703216957707350,-12923932675184918,-50117577593813938,-71533210831021933,-57588983465516728,-43675506480818380,-57588983465516728,-71533210831021933,-50117577593813938,-12923932675184918,5756952563764379,7063910781795621,-9892591147320229,-38782330562469060,-59657652138796743,-59657652138796743,-38782330562469060,-9892591147320229,7063910781795621,5756952563764379,-389064638270910,3945223165121276,12774233142839288,19767683708356204,21461188689440178,21080235176804152,21461188689440178,19767683708356204,12774233142839288,3945223165121276,-389064638270910,-559282817314271,-2167719645187931,-2794020058045279,-440379168292831,3904556435661018,7192304842677795,7192304842677795,3904556435661018,-440379168292831,-2794020058045279,-2167719645187931,-559282817314271,220717311809532,212144840286214,-735367446618886,-2518342108329798,-4186653712040063,-5070987911072932,-5292255663375342,-5070987911072932,-4186653712040063,-2518342108329798,-735367446618886,212144840286214,220717311809532,-3148117293898,186251388723417,556013467920487,780410858211518,570456104237975,43030932184632,-386259765246976,-386259765246976,43030932184632,570456104237975,780410858211518,556013467920487,186251388723417,-3148117293898,-22617105676829,-75949527622944,-72235049525285,91613941068828,399311174598746,716562779239750,924143071265507,991393537608904,924143071265507,716562779239750,399311174598746,91613941068828,-72235049525285,-75949527622944,-22617105676829,6116004775366,301656216327,-42110137817880,-114692235514759,-171185837165215,-171061178052876,-123943927046850,-79237621835311,-79237621835311,-123943927046850,-171061178052876,-171185837165215,-114692235514759,-42110137817880,301656216327,6116004775366,651137896460,7182783913890,17248274967212,17341223250196,-6138946906240,-51291333339050,-100758595174257,-136268735109410,-148737947403882,-136268735109410,-100758595174257,-51291333339050,-6138946906240,17341223250196,17248274967212,7182783913890,651137896460,-895667454461,-1887400950806,325653243531,9089748965186,22975555878583,35430006069594,40574504021300,38656052048778,35156474704860,35156474704860,38656052048778,40574504021300,35430006069594,22975555878583,9089748965186,325653243531,-1887400950806,-895667454461]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h29 : benchStep sparseNeighbors 171 v28 (168712252023193714150) 0 = v29 := by decide +kernel
private def v30 : Array Int := #[162977479964143885483,97672919897781033438,97672919897781033438,-25238244942826130989,-36107477730578723242,-25238244942826130989,-2120079966280751584,-15365954210853570151,-15365954210853570151,-2120079966280751584,3275801931194622595,8579880250344411540,10662135623140174824,8579880250344411540,3275801931194622595,-944547101977034619,-520436244828108051,1175789946942650371,1175789946942650371,-520436244828108051,-944547101977034619,-63690653631806118,-963574568222570256,-2088228111470645506,-2546645438026520960,-2088228111470645506,-963574568222570256,-63690653631806118,148085574689634611,414353619511552235,448953054768359151,288536006030484925,288536006030484925,448953054768359151,414353619511552235,148085574689634611,-46999931205961288,-17398384666519390,163935572794128590,379764632650214696,470880595317356430,379764632650214696,163935572794128590,-17398384666519390,-46999931205961288,-2303863366538931,-50457692544594142,-120827291354313818,-157443565184859251,-157163048781356581,-157163048781356581,-157443565184859251,-120827291354313818,-50457692544594142,-2303863366538931,6975173266383453,20244292146895168,17649827281614762,-10975322610141636,-46495202537766634,-62008317213357540,-46495202537766634,-10975322610141636,17649827281614762,20244292146895168,6975173266383453,-2123922131363095,-320366954841856,10857647939531118,26947457408441370,38723156449068351,43275041570134869,43275041570134869,38723156449068351,26947457408441370,10857647939531118,-320366954841856,-2123922131363095,-164034705598538,-2499387740667652,-5931512645144789,-6805553422547566,-3511665715611936,1274723069861064,3470114332715774,1274723069861064,-3511665715611936,-6805553422547566,-5931512645144789,-2499387740667652,-164034705598538,308402067233176,837542925574106,462818532145806,-1636314867122648,-4765680076135215,-7432739433616739,-8790935798636207,-8790935798636207,-7432739433616739,-4765680076135215,-1636314867122648,462818532145806,837542925574106,308402067233176,-72679983925149,46442634625852,601126896757149,1377622378525492,1816796667539980,1641936177187134,1161545934904149,917291368366440,1161545934904149,1641936177187134,1816796667539980,1377622378525492,601126896757149,46442634625852,-72679983925149,-14481527650152,-110129707461185,-227985658229253,-182714807095596,147741421854649,668694261113124,1153379720333403,1427348377478958,1427348377478958,1153379720333403,668694261113124,147741421854649,-182714807095596,-227985658229253,-110129707461185,-14481527650152,10515720283989,22755326148090,-7869072228750,-113627740427898,-261422620820651,-373140047207694,-403334617478108,-378865564706662,-360699764479722,-378865564706662,-403334617478108,-373140047207694,-261422620820651,-113627740427898,-7869072228750,22755326148090,10515720283989,-1236263054346,7263907599420,31633406895482,57890707339522,55722031378736,6119779654593,-77963870394935,-161296351557507,-211194155759654,-211194155759654,-161296351557507,-77963870394935,6119779654593,55722031378736,57890707339522,31633406895482,7263907599420,-1236263054346]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h30 : benchStep sparseNeighbors 171 v29 (192366494761590780953) 0 = v30 := by decide +kernel
private def v31 : Array Int := #[-845046742950784257757,199304677188520064690,199304677188520064690,44079407990067988461,114137441488202664596,44079407990067988461,-28748516972140667005,-59589740977054589602,-59589740977054589602,-28748516972140667005,4994816937258517286,-2892742920684981996,-11220568027133016480,-2892742920684981996,4994816937258517286,1728100464512138170,9035122346811434125,15262496026101962218,15262496026101962218,9035122346811434125,1728100464512138170,-1345682475998418029,-2753595437627682908,-2117377243335704820,-1247804316995020420,-2117377243335704820,-2753595437627682908,-1345682475998418029,286264650007265439,-283689404268773412,-1805212848706835316,-3046739260730751264,-3046739260730751264,-1805212848706835316,-283689404268773412,286264650007265439,77925634111982148,508089851890446188,947402065724433623,1057698614944113264,1022275179798686080,1057698614944113264,947402065724433623,508089851890446188,77925634111982148,-70238158337276809,-149635351164823497,-54689564930371067,208239340160764617,427535094250231120,427535094250231120,208239340160764617,-54689564930371067,-149635351164823497,-70238158337276809,15496139694151286,-17599274378445596,-124210909014181940,-241445617937815220,-305592055770511788,-320766419497976692,-305592055770511788,-241445617937815220,-124210909014181940,-17599274378445596,15496139694151286,3991383865275407,27522290835634203,51784143814417089,45938089921913093,10515031184917097,-21760484329344116,-21760484329344116,10515031184917097,45938089921913093,51784143814417089,27522290835634203,3991383865275407,-3477364879223465,-7239474979228366,58843486497202,21959932043957900,47941363995071265,65732971404054112,71517657682719452,65732971404054112,47941363995071265,21959932043957900,58843486497202,-7239474979228366,-3477364879223465,647270870676271,-1244632315504207,-7250923052078342,-13845508565616292,-15927540594171775,-12990076408431011,-9400000526405519,-9400000526405519,-12990076408431011,-15927540594171775,-13845508565616292,-7250923052078342,-1244632315504207,647270870676271,230233466747691,1336276539948844,2313726005546407,1209453844079340,-2566000704577464,-7398002925861298,-11083719588887011,-12404082972506200,-11083719588887011,-7398002925861298,-2566000704577464,1209453844079340,2313726005546407,1336276539948844,230233466747691,-149538644954255,-253818281259362,233228204169572,1523454677659488,3045835832054655,3983379322229364,4117324568498595,3920000071896566,3920000071896566,4117324568498595,3983379322229364,3045835832054655,1523454677659488,233228204169572,-253818281259362,-149538644954255,14301443043012,-83067272561196,-339463665735242,-566379419655992,-459899361843210,79834353928672,830808147579729,1444203208537370,1674577314025284,1444203208537370,830808147579729,79834353928672,-459899361843210,-566379419655992,-339463665735242,-83067272561196,14301443043012,17779627883409,63668190273215,80040868858282,-34141374382430,-311039874254434,-656804507044544,-931651236588716,-1071358208339359,-1112055836503545,-1112055836503545,-1071358208339359,-931651236588716,-656804507044544,-311039874254434,-34141374382430,80040868858282,63668190273215,17779627883409]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h31 : benchStep sparseNeighbors 171 v30 (-1040392582746346324633) 0 = v31 := by decide +kernel
private def v32 : Array Int := #[-1841257756494107842008,-487525216283993540010,-487525216283993540010,225103860727527472679,367588688403066927098,225103860727527472679,-13408258970413065851,55765280581257397974,55765280581257397974,-13408258970413065851,-20878037081502076706,-70266390666156359458,-94439975743275218760,-70266390666156359458,-20878037081502076706,9930661370443850474,14221697826224247950,6819125864764672627,6819125864764672627,14221697826224247950,9930661370443850474,-1022919727377052711,5211260839013840718,15444266508853106435,20196759044071012268,15444266508853106435,5211260839013840718,-1022919727377052711,-1043356394264763105,-4162734194710791003,-6196300665294365517,-6137159875025512476,-6137159875025512476,-6196300665294365517,-4162734194710791003,-1043356394264763105,574480992395611321,823578029479713234,-369564010910655726,-2246500429503471140,-3123011103072813760,-2246500429503471140,-369564010910655726,823578029479713234,574480992395611321,-73812851737135659,319277579342152924,1148439379658823771,1830908536280079932,2089389753885306601,2089389753885306601,1830908536280079932,1148439379658823771,319277579342152924,-73812851737135659,-56323758014812795,-249281844172079668,-365647574675125198,-219800068447469988,62316943830776806,200365108300750432,62316943830776806,-219800068447469988,-365647574675125198,-249281844172079668,-56323758014812795,32301590671333658,46491761502667022,-46331027104625138,-233456055913633809,-409185732716632654,-500353299326141935,-500353299326141935,-409185732716632654,-233456055913633809,-46331027104625138,46491761502667022,32301590671333658,-3845452558780895,19599597940600798,72930460097086192,115949392058110582,115228407552239416,85823491598527168,69144973096608954,85823491598527168,115228407552239416,115949392058110582,72930460097086192,19599597940600798,-3845452558780895,-3155487188031137,-13670489494358651,-18747592524225916,-2516234976293139,33101707434543100,69865071763799774,91372749590543823,91372749590543823,69865071763799774,33101707434543100,-2516234976293139,-18747592524225916,-13670489494358651,-3155487188031137,1580190484411498,1926007950376372,-4193142101725305,-16779415807011548,-28932383087286006,-34466633405339302,-34154838192808867,-33127440086791928,-34154838192808867,-34466633405339302,-28932383087286006,-16779415807011548,-4193142101725305,1926007950376372,1580190484411498,-92350644029855,1227668627615414,4013795856504143,5775965104350772,3770222131476190,-1890200728377111,-8303331764505280,-12331697398435396,-12331697398435396,-8303331764505280,-1890200728377111,3770222131476190,5775965104350772,4013795856504143,1227668627615414,-92350644029855,-151158099358827,-584810089774350,-624137274831126,612138605613744,3114901062687845,5811668196387278,7621732008265926,8359296057157270,8504294887860782,8359296057157270,7621732008265926,5811668196387278,3114901062687845,612138605613744,-624137274831126,-584810089774350,-151158099358827,77969633316227,29054667223507,-393004122405653,-1136842090787386,-1717224662926176,-1622756118757688,-817520213875502,231304283024838,935366477719750,935366477719750,231304283024838,-817520213875502,-1622756118757688,-1717224662926176,-1136842090787386,-393004122405653,29054667223507,77969633316227]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h32 : benchStep sparseNeighbors 171 v31 (-2239867110871147971388) 0 = v32 := by decide +kernel
private def v33 : Array Int := #[3547544239366150448673,-1736090423647506982241,-1736090423647506982241,-77579506270082280789,-413312149950417338714,-77579506270082280789,189724713561126434489,470343204332007153682,470343204332007153682,189724713561126434489,-59522290439901326885,-51920167522944042766,-15363968440268577714,-51920167522944042766,-59522290439901326885,-2467998143641040749,-53739113164582965910,-108024517165518538938,-108024517165518538938,-53739113164582965910,-2467998143641040749,9935831620482137084,28214671118138995628,34115383033753895570,32252464997184533172,34115383033753895570,28214671118138995628,9935831620482137084,-3787594900212519159,-2597301929353283107,7739568837716516808,17938053480027955810,17938053480027955810,7739568837716516808,-2597301929353283107,-3787594900212519159,25686362819967394,-3533456648489621818,-8802609344090010723,-11905737364137960946,-12588541101287354030,-11905737364137960946,-8802609344090010723,-3533456648489621818,25686362819967394,588152969550871782,1857756130949807801,2018752491068695178,464281568513310324,-1186531190279371129,-1186531190279371129,464281568513310324,2018752491068695178,1857756130949807801,588152969550871782,-244301343735214647,-176345870686878844,718847963363168092,2033375496464288848,2991324297975892388,3302706796779882944,2991324297975892388,2033375496464288848,718847963363168092,-176345870686878844,-244301343735214647,5922148869674130,-227104980582496953,-613013861102974879,-809786603333502980,-690240580705702342,-491888515216111229,-491888515216111229,-690240580705702342,-809786603333502980,-613013861102974879,-227104980582496953,5922148869674130,35075211929544668,115460277693721410,114445896896234209,-61042742910683378,-337902125775285839,-563927830039582622,-646314116274141888,-563927830039582622,-337902125775285839,-61042742910683378,114445896896234209,115460277693721410,35075211929544668,-14009743618351676,-8416068481786083,55370775658298347,157522168171216404,235127619905231325,256904884577705338,248924007769878924,248924007769878924,256904884577705338,235127619905231325,157522168171216404,55370775658298347,-8416068481786083,-14009743618351676,-94161254069206,-14197463815584038,-37481728914364828,-44843165453703404,-18780555351001810,29686025425365610,73008718699271691,89772427998599120,73008718699271691,29686025425365610,-18780555351001810,-44843165453703404,-37481728914364828,-14197463815584038,-94161254069206,2071890922893735,6218696282656682,4724500911399871,-9461500252454931,-32899465259248770,-54498725921001194,-66862341659537480,-71053716497523419,-71053716497523419,-66862341659537480,-54498725921001194,-32899465259248770,-9461500252454931,4724500911399871,6218696282656682,2071890922893735,-570136433264471,-3926845786540,3738946786765912,9426457994998072,12630013256144120,10176378141419660,3391215829811493,-3342331506069380,-6074069727116752,-3342331506069380,3391215829811493,10176378141419660,12630013256144120,9426457994998072,3738946786765912,-3926845786540,-570136433264471,-122103432135320,-1051002678222603,-2316734788169355,-2122227454549211,967441458756515,6391824382273445,12041948368920354,16098874329267444,18030261705762640,18030261705762640,16098874329267444,12041948368920354,6391824382273445,967441458756515,-2122227454549211,-2316734788169355,-1051002678222603,-122103432135320]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h33 : benchStep sparseNeighbors 171 v32 (4522594671934137528693) 0 = v33 := by decide +kernel
private def v34 : Array Int := #[13832895734279870385583,1320562159498143846929,1320562159498143846929,-1489334655704790732784,-2686653451171164218696,-1489334655704790732784,281321240099079503242,101892125709421348188,101892125709421348188,281321240099079503242,81597434729958385064,423418028682862178724,620797039287089143956,423418028682862178724,81597434729958385064,-75110900865863160083,-159604919120112058140,-162679918262375696586,-162679918262375696586,-159604919120112058140,-75110900865863160083,19361776144932152613,-7013629745624740304,-75618871897033503430,-111942161303473375116,-75618871897033503430,-7013629745624740304,19361776144932152613,3830759405459199553,29766410683545497820,56962458994339592232,67551191883257586384,67551191883257586384,56962458994339592232,29766410683545497820,3830759405459199553,-4875142448201461394,-11285311188817342616,-7813893044682343561,3564222250601047060,9691569851221247470,3564222250601047060,-7813893044682343561,-11285311188817342616,-4875142448201461394,1462795279347681704,-358362732373798216,-7261804833289057476,-14851425612998466384,-18922496992435600449,-18922496992435600449,-14851425612998466384,-7261804833289057476,-358362732373798216,1462795279347681704,190624267151170115,2080336878443161196,4310737783359435124,4693179136881860660,3431703575556297416,2625809184960820060,3431703575556297416,4693179136881860660,4310737783359435124,2080336878443161196,190624267151170115,-320870834694445522,-797832752065438621,-440986337254159854,1050024149332810502,2821194720075698566,3901660052520237251,3901660052520237251,2821194720075698566,1050024149332810502,-440986337254159854,-797832752065438621,-320870834694445522,98956614463257781,-24707015710531682,-572808363072919049,-1253606905239081760,-1632965252506534659,-1660516445623657036,-1613784674971629854,-1660516445623657036,-1632965252506534659,-1253606905239081760,-572808363072919049,-24707015710531682,98956614463257781,12367518378105341,140217328933263883,296687379911317708,280277828744375289,26387654137316325,-315083584015120911,-541631907268269437,-541631907268269437,-315083584015120911,26387654137316325,280277828744375289,296687379911317708,140217328933263883,12367518378105341,-19916620228385297,-49058505074515240,-16822921433830238,114269694052444412,290094456867859971,424899600250667870,487371287614488093,501758019943254392,487371287614488093,424899600250667870,290094456867859971,114269694052444412,-16822921433830238,-49058505074515240,-19916620228385297,5550471749536465,-3760213294380266,-41756591917983131,-88443387464774939,-104777555580597559,-75288742873191297,-22808813970145199,15448687307623780,15448687307623780,-22808813970145199,-75288742873191297,-104777555580597559,-88443387464774939,-41756591917983131,-3760213294380266,5550471749536465,894857966749272,8091660092659900,15926766100549519,10477174706062276,-15398863534256009,-52943189343100552,-86386198247000596,-106469776019336074,-112731572595660318,-106469776019336074,-86386198247000596,-52943189343100552,-15398863534256009,10477174706062276,15926766100549519,8091660092659900,894857966749272,-1621139111487074,-3012901499355686,561789808207558,11816111452351144,26326068178866426,35815781225240649,36058292682772042,30121094398425107,24712734801843952,24712734801843952,30121094398425107,36058292682772042,35815781225240649,26326068178866426,11816111452351144,561789808207558,-3012901499355686,-1621139111487074]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h34 : benchStep sparseNeighbors 171 v33 (17305076581574884350065) 0 = v34 := by decide +kernel
private def v35 : Array Int := #[-6693340246635306731014,10977469786902059281032,10977469786902059281032,-982877925864519520337,-133760740994451075334,-982877925864519520337,-882427066582548820808,-2748559673097502777370,-2748559673097502777370,-882427066582548820808,470023448795966463743,763323002443060625724,725260472259815660652,763323002443060625724,470023448795966463743,-65659337990846260767,184592142641923463385,534369197386956689408,534369197386956689408,184592142641923463385,-65659337990846260767,-48527360522483203014,-204244046060191478988,-316726977553988691530,-341495196552303227264,-316726977553988691530,-204244046060191478988,-48527360522483203014,32967733191458846423,54042160565606517917,10435430130063543969,-49791590221087405400,-49791590221087405400,10435430130063543969,54042160565606517917,32967733191458846423,-6350119236384259575,13287967030458036726,56894550293381270636,92617405078702015692,104385834282846065990,92617405078702015692,56894550293381270636,13287967030458036726,-6350119236384259575,-2962544034980928299,-15568388529157583462,-25305075658630654993,-22309089907367796350,-14460617743094654827,-14460617743094654827,-22309089907367796350,-25305075658630654993,-15568388529157583462,-2962544034980928299,2424428571030958757,4366975508164890252,-237613738259183188,-10499570217963282252,-19732079510995450296,-23178266728718131564,-19732079510995450296,-10499570217963282252,-237613738259183188,4366975508164890252,2424428571030958757,-532958886161542407,911588594862275204,4816850790757967392,8497553145317218077,9783085216161014134,9506066412517766403,9506066412517766403,9783085216161014134,8497553145317218077,4816850790757967392,911588594862275204,-532958886161542407,-192993003093607980,-1155650626524963820,-1940167801613518920,-1290070320619111446,668399588667965686,2619389353834380956,3399023399256621556,2619389353834380956,668399588667965686,-1290070320619111446,-1940167801613518920,-1155650626524963820,-192993003093607980,170198818093621127,317423070533803670,-79573448487197385,-1098976083343062393,-2206383855897834200,-2896455063395988844,-3141887304320934753,-3141887304320934753,-2896455063395988844,-2206383855897834200,-1098976083343062393,-79573448487197385,317423070533803670,170198818093621127,-34900728241253700,70328500436790292,371915918439752693,657015801044350232,665768478731015040,390672257761206982,62582002248010495,-77623864692315128,62582002248010495,390672257761206982,665768478731015040,657015801044350232,371915918439752693,70328500436790292,-34900728241253700,-14690315463356391,-81162819278137784,-131681086460888888,-54009063708160249,172289967704981586,448078299977683935,659574858033251776,762567832280224674,762567832280224674,659574858033251776,448078299977683935,172289967704981586,-54009063708160249,-131681086460888888,-81162819278137784,-14690315463356391,9008091231353605,16160770831306862,-14570069153082519,-91529897185246990,-173545108278303699,-209977286327032770,-191331135124575973,-151644068304913274,-132616707819736684,-151644068304913274,-191331135124575973,-209977286327032770,-173545108278303699,-91529897185246990,-14570069153082519,16160770831306862,9008091231353605,-2118043532606414,7927168756129656,32821636146204877,53291798793685779,42710203849398060,-5957692015718093,-73392511966435392,-132084946781720676,-164367519414727333,-164367519414727333,-132084946781720676,-73392511966435392,-5957692015718093,42710203849398060,53291798793685779,32821636146204877,7927168756129656,-2118043532606414]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h35 : benchStep sparseNeighbors 171 v34 (-9334464565631594424872) 0 = v35 := by decide +kernel
private def v36 : Array Int := #[-75877046773557021944851,3167490873407781954347,3167490873407781954347,7212722306227556607520,14492064375880073966650,7212722306227556607520,-2498091147722995208240,-3259041931836145907473,-3259041931836145907473,-2498091147722995208240,-171259488410992466,-1716741478595389320990,-2901734946534970924476,-1716741478595389320990,-171259488410992466,401844184855215245126,1181085287020957347590,1549322640625464520375,1549322640625464520375,1181085287020957347590,401844184855215245126,-182893490293972375415,-181843942729724630040,133865937325361585110,335701259223761184956,133865937325361585110,-181843942729724630040,-182893490293972375415,12452647837197092054,-139185725937312984248,-367208497897577771673,-500575094835767698543,-500575094835767698543,-367208497897577771673,-139185725937312984248,12452647837197092054,27724767657778371388,96680860626274136946,122768797238831662961,85154516834741024018,56730394229039910930,85154516834741024018,122768797238831662961,96680860626274136946,27724767657778371388,-15127103686345994028,-17200410129632099077,21567854931091462110,79514612241399243960,117323185471372048645,117323185471372048645,79514612241399243960,21567854931091462110,-17200410129632099077,-15127103686345994028,1783061181884694750,-10615678345746493596,-33691654961511444986,-49303220453774852616,-51158392968465084456,-49373261683144677440,-51158392968465084456,-49303220453774852616,-33691654961511444986,-10615678345746493596,1783061181884694750,1987373536274662161,7979477555653791254,10308265387852569979,3241081318745370326,-8940241228621401426,-17602781857943798811,-17602781857943798811,-8940241228621401426,3241081318745370326,10308265387852569979,7979477555653791254,1987373536274662161,-1200987624059081430,-1516681473959787818,2104168906645907552,8737275783888735642,14507118475399678677,17318232248886444182,17967136924062425212,17318232248886444182,14507118475399678677,8737275783888735642,2104168906645907552,-1516681473959787818,-1200987624059081430,159857839635732282,-815773841135605073,-2848439721463638538,-4193411146842296679,-3560661142197974975,-1607227957707204834,-34971477070225718,-34971477070225718,-1607227957707204834,-3560661142197974975,-4193411146842296679,-2848439721463638538,-815773841135605073,159857839635732282,144674183788917244,611793173086897118,779503773358697672,-22584230662670708,-1637303612752673858,-3266835280303861798,-4303151284334555293,-4633474939585399168,-4303151284334555293,-3266835280303861798,-1637303612752673858,-22584230662670708,779503773358697672,611793173086897118,144674183788917244,-90894685456731017,-109352928050484344,200972569551915443,804465595264644934,1333331121439552489,1486997140778846641,1320925188837636839,1122840051744521859,1122840051744521859,1320925188837636839,1486997140778846641,1333331121439552489,804465595264644934,200972569551915443,-109352928050484344,-90894685456731017,7279580591473713,-60666307760888556,-202099597153076144,-277803324957351516,-146473767681778456,176141820297632364,540554344630833599,801742381172715784,893112489121168134,801742381172715784,540554344630833599,176141820297632364,-146473767681778456,-277803324957351516,-202099597153076144,-60666307760888556,7279580591473713,16935259987483261,55872454676258930,62809669228039778,-30568126342726572,-217740898685583003,-414204702722373801,-539351060249047512,-580735234810651972,-580713242321097967,-580713242321097967,-580735234810651972,-539351060249047512,-414204702722373801,-217740898685583003,-30568126342726572,62809669228039778,55872454676258930,16935259987483261]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h36 : benchStep sparseNeighbors 171 v35 (-97831986347361140506915) 0 = v36 := by decide +kernel
private def v37 : Array Int := #[-36039842845697043639512,-51004769218041609416334,-51004769218041609416334,11902422169728714805284,14242342495598385308788,11902422169728714805284,2236767636307610386591,11329177177418129212991,11329177177418129212991,2236767636307610386591,-2631903154442211936514,-5928631357936101164690,-6852921539612141416176,-5928631357936101164690,-2631903154442211936514,816176594508849349669,186276081992516407115,-1418501300934815607435,-1418501300934815607435,186276081992516407115,816176594508849349669,93267164025374722892,1027507695072671046490,2016481651407112952665,2365226966230116813884,2016481651407112952665,1027507695072671046490,93267164025374722892,-197673587947232851329,-500043625218971885167,-479815512103871040742,-256331485120441765202,-256331485120441765202,-479815512103871040742,-500043625218971885167,-197673587947232851329,76805994647493135895,28127931597953505188,-223476379201384888887,-491446603552702603720,-596194785059309251760,-491446603552702603720,-223476379201384888887,28127931597953505188,76805994647493135895,1691740364284473465,86539046221540037834,198768984561586647188,246352741053796260662,238191054124942465657,238191054124942465657,246352741053796260662,198768984561586647188,86539046221540037834,1691740364284473465,-15775930940164034209,-45948364652098482108,-42002107291464042874,10533259332638145528,71618292489286562312,97124021289926330756,71618292489286562312,10533259332638145528,-42002107291464042874,-45948364652098482108,-15775930940164034209,7044869639519616756,4050509192951553028,-22245329742324133808,-58382456996766714730,-82997963237152242698,-91789308565226092739,-91789308565226092739,-82997963237152242698,-58382456996766714730,-22245329742324133808,4050509192951553028,7044869639519616756,-185223939184998448,7205818811916035926,18466486385129373840,22406561799603254880,15188459022993968915,4289032878119473100,-639042172255160694,4289032878119473100,15188459022993968915,22406561799603254880,18466486385129373840,7205818811916035926,-185223939184998448,-1260294108318872141,-4014954033401180714,-3664778012595755054,2772455983457685115,12539616261682377150,20659731540379505075,24706543514251484381,24706543514251484381,20659731540379505075,12539616261682377150,2772455983457685115,-3664778012595755054,-4014954033401180714,-1260294108318872141,571403399215414039,359881597149173224,-2069566455358456824,-5761853990995713980,-8223163537788405030,-8300421667375925480,-7098744414084532820,-6430565419320518304,-7098744414084532820,-8300421667375925480,-8223163537788405030,-5761853990995713980,-2069566455358456824,359881597149173224,571403399215414039,-18065471430981943,603779336057034088,1606506691549327720,1866946141048364924,661242945244000917,-1533186417850880365,-3617852646311499208,-4798006113043911845,-4798006113043911845,-3617852646311499208,-1533186417850880365,661242945244000917,1866946141048364924,1606506691549327720,603779336057034088,-18065471430981943,-78753278553877382,-276385506164519084,-214608448331495767,408555774953396202,1404189610636521467,2260853076196032960,2665720236027132144,2715983597202410492,2687738381192279352,2715983597202410492,2665720236027132144,2260853076196032960,1404189610636521467,408555774953396202,-214608448331495767,-276385506164519084,-78753278553877382,63152035267732643,26358202046108196,-237461576580432342,-634834151567970885,-869049921704230345,-727423906318776607,-278243772604559810,222232423233403904,533406393162133979,533406393162133979,222232423233403904,-278243772604559810,-727423906318776607,-869049921704230345,-634834151567970885,-237461576580432342,26358202046108196,63152035267732643]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h37 : benchStep sparseNeighbors 171 v36 (-42374824592512607548206) 0 = v37 := by decide +kernel
private def v38 : Array Int := #[303566164988881176363998,-60899847398411552941774,-60899847398411552941774,-23196481908717484507964,-55546339741789530796118,-23196481908717484507964,14671064834768530917071,26929156581504597132788,26929156581504597132788,14671064834768530917071,-2689411045127125021315,2848894900729087046572,7964089037094424881732,2848894900729087046572,-2689411045127125021315,-1324852213351649760017,-6118869872324495359815,-9632069498853312014637,-9632069498853312014637,-6118869872324495359815,-1324852213351649760017,1145967076415315659663,2132342354611010506432,1424362445136175854110,683297730703711160056,1424362445136175854110,2132342354611010506432,1145967076415315659663,-301842534948150521192,247937311443510493612,1572691253386282856179,2557920231800905105125,2557920231800905105125,1572691253386282856179,247937311443510493612,-301842534948150521192,-81314869763454834842,-559079566936969804466,-998056083662209116591,-1071274366306268220272,-1019174069096403806530,-1071274366306268220272,-998056083662209116591,-559079566936969804466,-81314869763454834842,101620745276770657412,217444179227755236754,106074491713079017451,-195811392245633671922,-434355279654060236093,-434355279654060236093,-195811392245633671922,106074491713079017451,217444179227755236754,101620745276770657412,-33161245455342838859,12257927804823853436,169265138724575499904,333357490579286469860,417413803998924867166,436040076098005870460,417413803998924867166,333357490579286469860,169265138724575499904,12257927804823853436,-33161245455342838859,-4704826874481443703,-51252450498021623603,-101409371562645057964,-99117120115705050057,-48542721838954657614,-2394967317301129963,-2394967317301129963,-48542721838954657614,-99117120115705050057,-101409371562645057964,-51252450498021623603,-4704826874481443703,8975440309715599827,21696909232418609408,10525238033008640087,-31660769085827443518,-81485477754134347223,-114871579897008537760,-125587464345710270516,-114871579897008537760,-81485477754134347223,-31660769085827443518,10525238033008640087,21696909232418609408,8975440309715599827,-3268892976221591899,385837893607126683,16598386700747743363,35762868905035131806,44503623141270083475,41324485595586845246,35486955927090250738,35486955927090250738,41324485595586845246,44503623141270083475,35762868905035131806,16598386700747743363,385837893607126683,-3268892976221591899,-314698646543646772,-4563125170256733832,-9608251607245783880,-8656862935992565952,377853114161543357,12726400786026564802,22219429208579134619,25619585974246079432,22219429208579134619,12726400786026564802,377853114161543357,-8656862935992565952,-9608251607245783880,-4563125170256733832,-314698646543646772,820043950554051661,2028732261986918189,954987945518015847,-3750925423970924498,-9986215118754080024,-14553621594008663697,-16348654779125707874,-16541446614365772333,-16541446614365772333,-16348654779125707874,-14553621594008663697,-9986215118754080024,-3750925423970924498,954987945518015847,2028732261986918189,820043950554051661,-204940740281660188,81248763206354850,1470160568246835699,3159149921630517114,3601124109418788051,2192298695133437746,-230213740135092027,-2306761325740461674,-3097232245358734748,-2306761325740461674,-230213740135092027,2192298695133437746,3601124109418788051,3159149921630517114,1470160568246835699,81248763206354850,-204940740281660188,-52395076507769186,-529448326031096165,-1099469904017877540,-912564171662762252,450487327703170177,2517748992523764272,4421381829137792401,5636866453787116805,6159360794790227727,6159360794790227727,5636866453787116805,4421381829137792401,2517748992523764272,450487327703170177,-912564171662762252,-1099469904017877540,-529448326031096165,-52395076507769186]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h38 : benchStep sparseNeighbors 171 v37 (405575703424964395196666) 0 = v38 := by decide +kernel
private def v39 : Array Int := #[416015105408871312368847,163923495939962608118142,163923495939962608118142,-74845965723927955688033,-114334345451248880633900,-74845965723927955688033,3892158528389074650081,-26329616296410375325919,-26329616296410375325919,3892158528389074650081,10076237649821472843811,31123960037062620535824,40291963966760744329446,31123960037062620535824,10076237649821472843811,-5529971486425294215035,-7240733056855813388855,-2830295257514408431982,-2830295257514408431982,-7240733056855813388855,-5529971486425294215035,753584917754720718835,-3052763999294860256268,-8804687800675897746660,-11299573643832462110804,-8804687800675897746660,-3052763999294860256268,753584917754720718835,753509951158401513967,2992022498865279580025,4293231893023124622416,4147823225624402948668,4147823225624402948668,4293231893023124622416,2992022498865279580025,753509951158401513967,-541857177380594431492,-809757505989469724808,100537731054000670582,1483214660528881130168,2104581171681153297520,1483214660528881130168,100537731054000670582,-809757505989469724808,-541857177380594431492,115225991813781416489,-251176133181175611105,-1032880234313195386461,-1646839943331247218479,-1867161227205435197191,-1867161227205435197191,-1646839943331247218479,-1032880234313195386461,-251176133181175611105,115225991813781416489,57921395709091443542,302506995713091873644,468607597646594469480,349282200236286004928,88293205621342644728,-38672885944872997780,88293205621342644728,349282200236286004928,468607597646594469480,302506995713091873644,57921395709091443542,-53741346411230253227,-94795368822218237595,10017964862853876249,239524289062300463445,452902149494062272023,562057146697956141773,562057146697956141773,452902149494062272023,239524289062300463445,10017964862853876249,-94795368822218237595,-53741346411230253227,14109027275322700489,-19472374435423957346,-110264426308292640508,-191220239353170599876,-208364082200638760228,-181199189733423309332,-163559182574438833970,-181199189733423309332,-208364082200638760228,-191220239353170599876,-110264426308292640508,-19472374435423957346,14109027275322700489,4483454386522345906,29830466489157842987,50105739520831158152,31687468967368000812,-22954638439151705530,-81420648588176851349,-115808587537216498241,-115808587537216498241,-81420648588176851349,-22954638439151705530,31687468967368000812,50105739520831158152,29830466489157842987,4483454386522345906,-4983241933937355881,-9822285128898961832,968299009652661611,29393716569973630124,59796193183576470410,77523114686463235126,82267326889458260011,82329877042607226048,82267326889458260011,77523114686463235126,59796193183576470410,29393716569973630124,968299009652661611,-9822285128898961832,-4983241933937355881,1590341638367966079,-1551382589275122547,-11264259449609171208,-20536067685425108844,-20790134035258384993,-11268531042693334020,1313786720355709690,9544920218234537422,9544920218234537422,1313786720355709690,-11268531042693334020,-20790134035258384993,-20536067685425108844,-11264259449609171208,-1551382589275122547,1590341638367966079,319449311221541160,2485077810457171656,4212084816661166208,1813270355253123024,-5417455605734115213,-14229795521817491024,-20958490720816486293,-24421320130407962450,-25377694290632012560,-24421320130407962450,-20958490720816486293,-14229795521817491024,-5417455605734115213,1813270355253123024,4212084816661166208,2485077810457171656,319449311221541160,-734389066312756353,-1275556957600952064,109396833759332132,3980327913562645450,8365458851910307185,10665291961393188375,10116700401309226796,8043767558052466427,6392233677478148110,6392233677478148110,8043767558052466427,10116700401309226796,10665291961393188375,8365458851910307185,3980327913562645450,109396833759332132,-1275556957600952064,-734389066312756353]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h39 : benchStep sparseNeighbors 171 v38 (537814800205694418252395) 0 = v39 := by decide +kernel
private def v40 : Array Int := #[-811672502264382303034690,390758290173657084165056,390758290173657084165056,27151692720692426808404,125495827839248554208380,27151692720692426808404,-59975384333454237634317,-140201844939374772132501,-140201844939374772132501,-59975384333454237634317,22245414022170587582015,17859715534190694676582,3928096966275673555846,17859715534190694676582,22245414022170587582015,536325511425519917523,20982479142973632729690,41240634244944783186969,41240634244944783186969,20982479142973632729690,536325511425519917523,-4837203035696473377311,-13536553034313880429274,-15982310838850016616825,-14974319665131806459948,-15982310838850016616825,-13536553034313880429274,-4837203035696473377311,2393992733249936142560,2038342987705917544724,-3133853683898193673485,-8075410493650797858692,-8075410493650797858692,-3133853683898193673485,2038342987705917544724,2393992733249936142560,-192197696198462405457,2020156636202716335516,5278991368783373002861,7132172850845999123516,7527753317895697763290,7132172850845999123516,5278991368783373002861,2020156636202716335516,-192197696198462405457,-432604919139586725411,-1498154332509791783148,-1789346053565011409402,-878713664078120133246,123414981349821658966,123414981349821658966,-878713664078120133246,-1789346053565011409402,-1498154332509791783148,-432604919139586725411,269196272293424799311,305801448028927357060,-382724917619838779300,-1430392935820142755264,-2188432560053250994726,-2433621749772272821380,-2188432560053250994726,-1430392935820142755264,-382724917619838779300,305801448028927357060,269196272293424799311,-42237320273228050910,186968209130090342354,614358847938305328590,881225590685987262576,849593569683823185314,719821243560625917442,719821243560625917442,849593569683823185314,881225590685987262576,614358847938305328590,186968209130090342354,-42237320273228050910,-38899799970974021680,-164755908256429429702,-213676809259759759604,-60353424055560765760,215631722442440269381,445806795291547470008,530098738854632668400,445806795291547470008,215631722442440269381,-60353424055560765760,-213676809259759759604,-164755908256429429702,-38899799970974021680,29133966701644225763,40371860628005946980,-37856849707564462320,-185143654826233687228,-311998193304578505105,-368536056334508778194,-377390404501190006833,-377390404501190006833,-368536056334508778194,-311998193304578505105,-185143654826233687228,-37856849707564462320,40371860628005946980,29133966701644225763,-5299871693283772394,17483335912511200868,67707310316029389379,101231498960744797148,83590996706701441519,27733488723368549212,-26517537457732641304,-47992680859047401616,-26517537457732641304,27733488723368549212,83590996706701441519,101231498960744797148,67707310316029389379,17483335912511200868,-5299871693283772394,-3730097401533765612,-17782282246959184978,-24916081222032242380,-5296563155722256655,37738059897880051433,82654674312503052916,112687019900238249796,125656896449615758161,125656896449615758161,112687019900238249796,82654674312503052916,37738059897880051433,-5296563155722256655,-24916081222032242380,-17782282246959184978,-3730097401533765612,2065473424911429318,3404333053133930968,-4427569125852021493,-20659911158634276422,-34711976073944366277,-37652619041799905348,-30445392015201384581,-21041476837327637204,-16968332469390553836,-21041476837327637204,-30445392015201384581,-37652619041799905348,-34711976073944366277,-20659911158634276422,-4427569125852021493,3404333053133930968,2065473424911429318,-956107646379410904,2179534889125288595,9401933583080031250,14500210857583928549,11041434624474841636,-1165091874332072256,-16479226723188322515,-28870876772437073837,-35363013185509360473,-35363013185509360473,-28870876772437073837,-16479226723188322515,-1165091874332072256,11041434624474841636,14500210857583928549,9401933583080031250,2179534889125288595,-956107646379410904]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h40 : benchStep sparseNeighbors 171 v39 (-1139519494144307519270974) 0 = v40 := by decide +kernel
private def v41 : Array Int := #[-2205922350800308072568865,-268266691530784237852850,-268266691530784237852850,316076888740076628606618,555416275909949477681918,316076888740076628606618,-72945022662321063065500,-25741896212421660517606,-25741896212421660517606,-72945022662321063065500,-20596864144864390310522,-111780604896464332712298,-162202990320478588537900,-111780604896464332712298,-20596864144864390310522,24854137095133866505120,52363225439567688316990,53054295384402961072314,53054295384402961072314,52363225439567688316990,24854137095133866505120,-8567891801932506824467,-396219916339613475684,22502976510923737495260,34365825824887937422904,22502976510923737495260,-396219916339613475684,-8567891801932506824467,-970901107986301902528,-11814469015672521999133,-23144767159479405233690,-27505968512789117722144,-27505968512789117722144,-23144767159479405233690,-11814469015672521999133,-970901107986301902528,2483390117803273969517,6231629007465961092138,5388759073213307787623,842181826401780759694,-1639645322909954152420,842181826401780759694,5388759073213307787623,6231629007465961092138,2483390117803273969517,-1115354308385902032234,-470915502291255626994,3109162154958195887419,7126407651540788625951,9282573176187874596420,9282573176187874596420,7126407651540788625951,3109162154958195887419,-470915502291255626994,-1115354308385902032234,17927417746202923093,-1242960839907396817604,-2916507435241725999588,-3508398034946410868784,-3049898555076264948168,-2690392670285606836636,-3049898555076264948168,-3508398034946410868784,-2916507435241725999588,-1242960839907396817604,17927417746202923093,252508773196111690283,768686530471240244745,717240096909845657326,-193887137430973517039,-1356340143892792830583,-2076733962434894574942,-2076733962434894574942,-1356340143892792830583,-193887137430973517039,717240096909845657326,768686530471240244745,252508773196111690283,-137487401200007307869,-105330709453430005180,353217220222607325934,1000397503676160908610,1435738281966709868839,1569218813705823255510,1576475268701966761234,1569218813705823255510,1435738281966709868839,1000397503676160908610,353217220222607325934,-105330709453430005180,-137487401200007307869,13655524876259353774,-127187945004783097692,-354265702437642743027,-439062780660017254122,-287076927343792971070,-26734128806144864641,155468854993701310461,155468854993701310461,-26734128806144864641,-287076927343792971070,-439062780660017254122,-354265702437642743027,-127187945004783097692,13655524876259353774,25104922965662476041,89214902483404362370,91017201415942983641,-39260700768909523872,-247784126236315741624,-428119096177377180372,-527841736621523629474,-556502091018613779952,-527841736621523629474,-428119096177377180372,-247784126236315741624,-39260700768909523872,91017201415942983641,89214902483404362370,25104922965662476041,-17612347462197597086,-17485950477056670043,37024320541372850699,126388900720043352881,189816011708482763303,193651554171187002031,158040653175225697200,125823888726355773997,125823888726355773997,158040653175225697200,193651554171187002031,189816011708482763303,126388900720043352881,37024320541372850699,-17485950477056670043,-17612347462197597086,897662894346043047,-12293006877228222920,-36051797133827813013,-43810544095492116620,-15994690708133617612,37591047523716958720,91297494837988363808,126696301907315635230,138504812853557520968,126696301907315635230,91297494837988363808,37591047523716958720,-15994690708133617612,-43810544095492116620,-36051797133827813013,-12293006877228222920,897662894346043047,4245008314036717913,13915632414745980632,15656509673991126619,-4644112076931425029,-42036768249326786406,-77802387214457752504,-98133979703770436022,-103329108761226704773,-102243699264664625350,-102243699264664625350,-103329108761226704773,-98133979703770436022,-77802387214457752504,-42036768249326786406,-4644112076931425029,15656509673991126619,13915632414745980632,4245008314036717913]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h41 : benchStep sparseNeighbors 171 v40 (-2987438931147622240898977) 0 = v41 := by decide +kernel
private def v42 : Array Int := #[858918526338558370797885,-1602695877681066204133179,-1602695877681066204133179,188462665504422516245962,44136601993741460472324,188462665504422516245962,157957523486326245066192,498822650558340461455232,498822650558340461455232,157957523486326245066192,-107508265024083840955688,-176069252516115053042224,-168936411448966064315180,-176069252516115053042224,-107508265024083840955688,22802249576431177706317,-32362279967207771425810,-111697272057160596942730,-111697272057160596942730,-32362279967207771425810,22802249576431177706317,11672547055135429127775,56193211068540858260080,88736391060250450380690,96102606765075161690860,88736391060250450380690,56193211068540858260080,11672547055135429127775,-11667341692335793761945,-21459391905058558556608,-10982740034262427154384,5420603167034978569604,5420603167034978569604,-10982740034262427154384,-21459391905058558556608,-11667341692335793761945,3674458088802501530382,-2274974279975301884096,-17649855534785200867621,-30492641094236506098260,-34762427020398924732060,-30492641094236506098260,-17649855534785200867621,-2274974279975301884096,3674458088802501530382,787441193350824448012,6549358696692406099648,11850974759740665010346,12064379640738483214204,9871226105858618044841,9871226105858618044841,12064379640738483214204,11850974759740665010346,6549358696692406099648,787441193350824448012,-1337119844625946914810,-2998923200791594833652,-1589759262707995285676,2718936534857227217992,6777116016168958111426,8311881317353430146620,6777116016168958111426,2718936534857227217992,-1589759262707995285676,-2998923200791594833652,-1337119844625946914810,543795837564005854789,-7398041286059226148,-2231054158210087854942,-4627869731528213264180,-5823960594216010784584,-6027671249281769173585,-6027671249281769173585,-5823960594216010784584,-4627869731528213264180,-2231054158210087854942,-7398041286059226148,543795837564005854789,33645643614157941185,755471475247526112374,1587664938506156808352,1586168753664379109868,705577979908279980787,-292125829471454329632,-704092587470740017942,-292125829471454329632,705577979908279980787,1586168753664379109868,1587664938506156808352,755471475247526112374,33645643614157941185,-150355520755723567150,-403196184315473356291,-266607714248589571291,425227267112107254951,1294435653763015736690,1917388190523540653894,2190084980955209053138,2190084980955209053138,1917388190523540653894,1294435653763015736690,425227267112107254951,-266607714248589571291,-403196184315473356291,-150355520755723567150,67772129420409449015,22128074317397896420,-268086224466514798641,-633890495489506638948,-810051939070427164102,-737744711661364507578,-572021919106853043307,-493097985802933090032,-572021919106853043307,-737744711661364507578,-810051939070427164102,-633890495489506638948,-268086224466514798641,22128074317397896420,67772129420409449015,-3776371494276373875,85386994517186056091,209272712913014099216,218791598093263339539,54591984701588430524,-199158015168279138965,-418491593156054034780,-535278170977682782031,-535278170977682782031,-418491593156054034780,-199158015168279138965,54591984701588430524,218791598093263339539,209272712913014099216,85386994517186056091,-3776371494276373875,-11744713610643121461,-40680290089998929844,-25552783311344457294,64685853093196561520,190146260392966419374,282834003091296323004,314516468312448152386,308094041567236025850,300552982738013567754,308094041567236025850,314516468312448152386,282834003091296323004,190146260392966419374,64685853093196561520,-25552783311344457294,-40680290089998929844,-11744713610643121461,14813295309092023679,8506174005145664659,-39073283673241480330,-106242599804655589420,-142251734095014911765,-118574391137513881320,-52242953613979134749,17616117776868937666,59628306734981826075,59628306734981826075,17616117776868937666,-52242953613979134749,-118574391137513881320,-142251734095014911765,-106242599804655589420,-39073283673241480330,8506174005145664659,14813295309092023679]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h42 : benchStep sparseNeighbors 171 v41 (1395451909400126846503585) 0 = v42 := by decide +kernel
private def v43 : Array Int := #[7695284656533853099888687,-511178083844343856617008,-511178083844343856617008,-901779101642658037139431,-1830821123236606452863970,-901779101642658037139431,403707798522564083703282,544373777577749565882306,544373777577749565882306,403707798522564083703282,-27671759420565401695525,236275945547248432882016,422112251970129622940556,236275945547248432882016,-27671759420565401695525,-72004786867615324993643,-227542937892137004593555,-304226218164123873654394,-304226218164123873654394,-227542937892137004593555,-72004786867615324993643,45868727047577683647844,58406775785288300077980,2674128942020202997620,-35080555659750335984872,2674128942020202997620,58406775785288300077980,45868727047577683647844,-8387361041095929782547,25290846582317563719809,80748316761746021687885,114021792843462732656450,114021792843462732656450,80748316761746021687885,25290846582317563719809,-8387361041095929782547,-6605516082267865098381,-28701797586943980545798,-41294392913053645468798,-36038813675814472925416,-30401623642685818967630,-36038813675814472925416,-41294392913053645468798,-28701797586943980545798,-6605516082267865098381,5887773740077365881568,9449217298419098985316,-181914205180381505549,-16924243212396238581276,-28230465034515941313229,-28230465034515941313229,-16924243212396238581276,-181914205180381505549,9449217298419098985316,5887773740077365881568,-1675084211162823756999,2171468583213141266084,11261422900760402375212,18650880828195887001536,21114791755309978665488,21241341745491613965364,21114791755309978665488,18650880828195887001536,11261422900760402375212,2171468583213141266084,-1675084211162823756999,-555400767050322087399,-3680164952309940827889,-6050116544143326691436,-4634090746704207616555,-746036279346971457192,2241147073082413952303,2241147073082413952303,-746036279346971457192,-4634090746704207616555,-6050116544143326691436,-3680164952309940827889,-555400767050322087399,745715607740335043722,1487904479834198450596,261807582279275824812,-2846018050448741338342,-5945963557264742877944,-7742673279581490288292,-8259424195596028900158,-7742673279581490288292,-5945963557264742877944,-2846018050448741338342,261807582279275824812,1487904479834198450596,745715607740335043722,-279650336963508069671,126195733708254012897,1463190776594295381797,2757719197125028280569,3086565540476515327820,2588206154386832890098,2046134849626769226119,2046134849626769226119,2588206154386832890098,3086565540476515327820,2757719197125028280569,1463190776594295381797,126195733708254012897,-279650336963508069671,-46616823415415988514,-459206092687102117760,-853502008729894231355,-646135027878572509020,203461683257561136674,1212100377784943009430,1922860709880715292611,2165569781741346455600,1922860709880715292611,1212100377784943009430,203461683257561136674,-646135027878572509020,-853502008729894231355,-459206092687102117760,-46616823415415988514,100734120236953453801,229163471755201683638,97353512243184597635,-383279908855255926955,-951328588150686860098,-1314345787782512800546,-1421592307034495293645,-1410242644738273356546,-1410242644738273356546,-1421592307034495293645,-1314345787782512800546,-951328588150686860098,-383279908855255926955,97353512243184597635,229163471755201683638,100734120236953453801,-21137192270037615381,13746016432826287790,173349386955500717233,344163454188228899650,360077313746815861502,189279353487230847250,-61348399502911021974,-261455888571424332930,-335111645350929860212,-261455888571424332930,-61348399502911021974,189279353487230847250,360077313746815861502,344163454188228899650,173349386955500717233,13746016432826287790,-21137192270037615381,-3238539605497456802,-76684992064791507956,-163969499200853311899,-142191947986404287869,30015122543993510154,278485575775268695864,496392198043099531736,629995863000686869562,685891448817100357345,685891448817100357345,629995863000686869562,496392198043099531736,278485575775268695864,30015122543993510154,-142191947986404287869,-163969499200853311899,-76684992064791507956,-3238539605497456802]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h43 : benchStep sparseNeighbors 171 v42 (10900676411895985508155045) 0 = v43 := by decide +kernel
private def v44 : Array Int := #[3891879009186210248278299,4451506347810244753268278,4451506347810244753268278,-1393917630980636659895390,-1737166815818504655748266,-1393917630980636659895390,-148801137938225440070634,-1126130451261572784595241,-1126130451261572784595241,-148801137938225440070634,340436019310060186998100,810752912593616992582670,952847009921748250219856,810752912593616992582670,340436019310060186998100,-150939194479836422563256,-106545914177747664385946,94212614743387044587371,94212614743387044587371,-106545914177747664385946,-150939194479836422563256,3305474458894609021599,-144965705426090857534040,-313672826325514159810506,-375060592757281876000648,-313672826325514159810506,-144965705426090857534040,3305474458894609021599,35852259960683401723474,106640268053518449616566,123060337564220681057645,95923245568978329464037,95923245568978329464037,123060337564220681057645,106640268053518449616566,35852259960683401723474,-21752167589543445461461,-21729120360861159150150,24192394663728511849655,77919384802557110013402,99505028266264636835610,77919384802557110013402,24192394663728511849655,-21729120360861159150150,-21752167589543445461461,3340085588201551396020,-16168562650341317626864,-47558912685018476233808,-65979913245058575545968,-69239012064610879156699,-69239012064610879156699,-65979913245058575545968,-47558912685018476233808,-16168562650341317626864,3340085588201551396020,3823676603930244232364,15193048231640775965772,19405445213800211439396,9889930212442581880128,-3767374879489236432494,-9749052412247097390876,-3767374879489236432494,9889930212442581880128,19405445213800211439396,15193048231640775965772,3823676603930244232364,-3121629075898231090570,-4359420877029856994342,2534425316789929683322,14324169297752507011834,23684092073037838836536,27849146819359515937513,27849146819359515937513,23684092073037838836536,14324169297752507011834,2534425316789929683322,-4359420877029856994342,-3121629075898231090570,779049109528622306423,-1638656019038102652060,-6867485093348486744705,-10524078528231457752734,-10294046661218062482463,-8075935955111727166774,-6910782713744614219740,-8075935955111727166774,-10294046661218062482463,-10524078528231457752734,-6867485093348486744705,-1638656019038102652060,779049109528622306423,366088425346070950345,2104452425788324457329,3133989956338289828499,1522872504280333823741,-2030494195159118899515,-5420975359077290310256,-7279325979541855324022,-7279325979541855324022,-5420975359077290310256,-2030494195159118899515,1522872504280333823741,3133989956338289828499,2104452425788324457329,366088425346070950345,-408958837658455049992,-727056451402177995370,198118993124803438594,2236261151241047780632,4144575711574714448155,5065155993184616553012,5180176211767122931056,5117505829538422324368,5180176211767122931056,5065155993184616553012,4144575711574714448155,2236261151241047780632,198118993124803438594,-727056451402177995370,-408958837658455049992,175155472502574367533,-120639880234053049815,-949311697373320975549,-1649371344580924241686,-1590942374024733391095,-829427880158358182363,87568367070536790045,660028005926938904878,660028005926938904878,87568367070536790045,-829427880158358182363,-1590942374024733391095,-1649371344580924241686,-949311697373320975549,-120639880234053049815,175155472502574367533,34556604999490776833,241455295411973419436,378265007432183868945,135323478647834471700,-492664991011220834135,-1192067687870926593516,-1681726568857415178573,-1912407684808822305470,-1971614168985194664262,-1912407684808822305470,-1681726568857415178573,-1192067687870926593516,-492664991011220834135,135323478647834471700,378265007432183868945,241455295411973419436,34556604999490776833,-97822184334829123337,-174599214643562096292,-31781536662868790802,383558464486869815138,840534395723909169147,1075763987821139750642,1036412392760275390702,859479358785864534177,719319777895433033765,719319777895433033765,859479358785864534177,1036412392760275390702,1075763987821139750642,840534395723909169147,383558464486869815138,-31781536662868790802,-174599214643562096292,-97822184334829123337]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h44 : benchStep sparseNeighbors 171 v43 (4914235176874897961512315) 0 = v44 := by decide +kernel
private def v45 : Array Int := #[-17984364239946240609726434,5212300910197313685902921,5212300910197313685902921,1439407942791941872854137,3862916531136070617555294,1439407942791941872854137,-1368859150338532264909861,-2642416113483574297507005,-2642416113483574297507005,-1368859150338532264909861,404466665997807465562834,6018140597649592753506,-442329847849137494850400,6018140597649592753506,404466665997807465562834,92229874165116274099713,635823820415622784260339,1062533203998208587192797,1062533203998208587192797,635823820415622784260339,92229874165116274099713,-153412371891725428757256,-338151854906464507063898,-313376014484534342811581,-247073932026297571518196,-313376014484534342811581,-338151854906464507063898,-153412371891725428757256,66464454562008454026554,19715640860575186968183,-153963238662822616400886,-292325422880775278440460,-292325422880775278440460,-153963238662822616400886,19715640860575186968183,66464454562008454026554,1294662537682476342480,81205279753027123867562,172352044129358029757687,207462080753522704504280,209207236613849120641480,207462080753522704504280,172352044129358029757687,81205279753027123867562,1294662537682476342480,-18904005404313742890189,-53101621601780542044231,-50389826166289747153803,-8563589950390388079816,28689060467415958322975,28689060467415958322975,-8563589950390388079816,-50389826166289747153803,-53101621601780542044231,-18904005404313742890189,11052083866914239276880,8575649195350762129896,-21785902276733999319616,-59892494224975730924504,-83544808617076615439366,-90314480249481199303360,-83544808617076615439366,-59892494224975730924504,-21785902276733999319616,8575649195350762129896,11052083866914239276880,-1395351182609093107615,9923379964076129394123,27171678244583692925221,34695767626621041604185,29925888833735578747744,23030092931804679564165,23030092931804679564165,29925888833735578747744,34695767626621041604185,27171678244583692925221,9923379964076129394123,-1395351182609093107615,-2289744243801938334956,-8331043554621338237366,-9330867646890864063574,-810558830902897607786,11956777333210751719091,21628108178815532437568,24987769769411866893434,21628108178815532437568,11956777333210751719091,-810558830902897607786,-9330867646890864063574,-8331043554621338237366,-2289744243801938334956,1747486246256313718390,2111534013897505876431,-2444436037952079896469,-9907230997585011339668,-15506496339487145720545,-17434470586079024388706,-17389337966169941765368,-17389337966169941765368,-17434470586079024388706,-15506496339487145720545,-9907230997585011339668,-2444436037952079896469,2111534013897505876431,1747486246256313718390,-306452433787585727307,1189749428993369770912,4148964040011238853855,5759243446712483906208,4373425199363787684412,1131422856017606777122,-1770043142898631061975,-2878243523695586976176,-1770043142898631061975,1131422856017606777122,4373425199363787684412,5759243446712483906208,4148964040011238853855,1189749428993369770912,-306452433787585727307,-253586817481043903538,-1290451211087222364997,-1785360197012333507632,-463215439395589509853,2217304959194332377087,4832563441076792628028,6481798077054082722540,7161256560509003980615,7161256560509003980615,6481798077054082722540,4832563441076792628028,2217304959194332377087,-463215439395589509853,-1785360197012333507632,-1290451211087222364997,-253586817481043903538,144189368936156567340,260956453393765076402,-341395875723565109892,-1488990165322503198140,-2380759544283700834808,-2482585433470312444822,-1950443134221430366425,-1326945228163836579970,-1066119801972900733654,-1326945228163836579970,-1950443134221430366425,-2482585433470312444822,-2380759544283700834808,-1488990165322503198140,-341395875723565109892,260956453393765076402,144189368936156567340,-140042609644071319459,146408179413766282130,828679552687465007227,1322341345141058718990,1101980939944623203345,192214109602037132198,-938550910121337487270,-1838402083010529059576,-2305222717112719401790,-2305222717112719401790,-1838402083010529059576,-938550910121337487270,192214109602037132198,1101980939944623203345,1322341345141058718990,828679552687465007227,146408179413766282130,-140042609644071319459]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h45 : benchStep sparseNeighbors 171 v44 (-26887376935566730116262990) 0 = v45 := by decide +kernel
private def v46 : Array Int := #[-24619324004474791680199725,-7469738855820914433414082,-7469738855820914433414082,5063942177511277741041349,8018585479011362522500106,5063942177511277741041349,-792523364096175366336528,854737502854418025895671,854737502854418025895671,-792523364096175366336528,-634787315160143613796303,-2350781421259605220251296,-3147729537775432235121404,-2350781421259605220251296,-634787315160143613796303,548726259615240314002019,913720015367783069733371,701595370651511555026465,701595370651511555026465,913720015367783069733371,548726259615240314002019,-159741885318764591969448,127017710402231857358512,666842575937471398029696,913663533265797931881512,666842575937471398029696,127017710402231857358512,-159741885318764591969448,-51196788740440641579031,-325505687016618944570237,-544323526528318207085789,-590069290687057984025363,-590069290687057984025363,-544323526528318207085789,-325505687016618944570237,-51196788740440641579031,75664107308941292959696,156335354321553857896870,95466346587622263705520,-44603910283365174199020,-112348563319673231226410,-44603910283365174199020,95466346587622263705520,156335354321553857896870,75664107308941292959696,-32179226001833064294975,-4142361277127023670,110213715828504493257082,214676056341954599067269,262935499017839580646193,262935499017839580646193,214676056341954599067269,110213715828504493257082,-4142361277127023670,-32179226001833064294975,-1800327427495944473785,-45644387207254222657812,-92940846926490523463236,-99662470550134129640672,-77125522191891101672796,-63651310435711955104452,-77125522191891101672796,-99662470550134129640672,-92940846926490523463236,-45644387207254222657812,-1800327427495944473785,10354676032567092098681,27742148922727398923442,21267468031520172137228,-13434610921082604459850,-52126556771600341038861,-74287429152790157099815,-74287429152790157099815,-52126556771600341038861,-13434610921082604459850,21267468031520172137228,27742148922727398923442,10354676032567092098681,-5867374477076611750160,-3425485133280340132060,15601788787598495238055,39079628220452465124710,52498238882703085072460,55076720315913910770360,54537726288900540472730,55076720315913910770360,52498238882703085072460,39079628220452465124710,15601788787598495238055,-3425485133280340132060,-5867374477076611750160,705086765301351585080,-5979024121114434125634,-15549400698475985004114,-17959690209156715697754,-10690635025974787155535,50430919488172385893,7143782729384215138777,7143782729384215138777,50430919488172385893,-10690635025974787155535,-17959690209156715697754,-15549400698475985004114,-5979024121114434125634,705086765301351585080,1393197646681417220767,4625720458277916848740,4367515215243356639597,-2075188276363321830636,-11473192634070941371768,-19023223350970138136246,-22927574582363859649973,-23996249097119137693456,-22927574582363859649973,-19023223350970138136246,-11473192634070941371768,-2075188276363321830636,4367515215243356639597,4625720458277916848740,1393197646681417220767,-1191757822544886448562,-1236089441617393401055,1754660777475728441885,6470402539299517596570,9638671670003461429165,9770922523938066749914,8077811352319505377395,6601702940832131351380,6601702940832131351380,8077811352319505377395,9770922523938066749914,9638671670003461429165,6470402539299517596570,1754660777475728441885,-1236089441617393401055,-1191757822544886448562,13735205682416135535,-766156803254443521730,-2152824222199770268150,-2546408771329507039850,-923291029447412440185,1972328921246693448810,4727877863364859778930,6482866901245507141710,7058177230464895997710,6482866901245507141710,4727877863364859778930,1972328921246693448810,-923291029447412440185,-2546408771329507039850,-2152824222199770268150,-766156803254443521730,13735205682416135535,290597548349922849470,1093782765373315331510,1388310102225024967630,100274451586019902540,-2355194254863108181760,-4699914947930727563555,-6079216541100234738625,-6521161989619323835455,-6536689830259985774990,-6536689830259985774990,-6521161989619323835455,-6079216541100234738625,-4699914947930727563555,-2355194254863108181760,100274451586019902540,1388310102225024967630,1093782765373315331510,290597548349922849470]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h46 : benchStep sparseNeighbors 171 v45 (-35043925824869419052005567) 0 = v46 := by decide +kernel
private def v47 : Array Int := #[23337670963618628062222493,-19006535203773065850072352,-19006535203773065850072352,611060761948690748645167,-3102118350910437332954124,611060761948690748645167,2933110943945946932889421,7646230836245845467727898,7646230836245845467727898,2933110943945946932889421,-1680858510372757202852434,-2104987328158038564598728,-1588897095507351278658320,-2104987328158038564598728,-1680858510372757202852434,246208525291106721326132,-941386819813293709630907,-2302689463812473500701656,-2302689463812473500701656,-941386819813293709630907,246208525291106721326132,299041494260412585211263,1099717752056793038139612,1521603812471948222888708,1556737311803849938061596,1521603812471948222888708,1099717752056793038139612,299041494260412585211263,-253248110704888385683119,-376442789276115461673366,-70852255059716583700892,289160818384854733374626,289160818384854733374626,-70852255059716583700892,-376442789276115461673366,-253248110704888385683119,72955197218003024999194,-95362448393268663250640,-433207997336289375633825,-673663478587632978918580,-743475403905167155156380,-673663478587632978918580,-433207997336289375633825,-95362448393268663250640,72955197218003024999194,28215250312913998804429,171448717323421833697625,273870297413228940542081,247223658408575932096307,179882249129152717510784,179882249129152717510784,247223658408575932096307,273870297413228940542081,171448717323421833697625,28215250312913998804429,-39726788253792795930664,-77914925762849088194996,-27264427179723418387694,89262235359394521689608,187883788449557596829662,223045095346316643747164,187883788449557596829662,89262235359394521689608,-27264427179723418387694,-77914925762849088194996,-39726788253792795930664,16648961884874502567437,-3646266916344747789693,-69596279124048991294691,-131884539113549271808371,-156935073617280997030313,-157576371947179103672834,-157576371947179103672834,-156935073617280997030313,-131884539113549271808371,-69596279124048991294691,-3646266916344747789693,16648961884874502567437,1655253543473669426067,26302814446225955380270,51154669133786995351452,47282559545607645134604,17954976737196815626717,-12183807103914485068816,-24133852214984062381356,-12183807103914485068816,17954976737196815626717,47282559545607645134604,51154669133786995351452,26302814446225955380270,1655253543473669426067,-5827480493231711806287,-15143937870010311812917,-9470083737072959908432,14893000373165925000712,43172191828445927377295,62077308968692426039843,69884836574203841424331,69884836574203841424331,62077308968692426039843,43172191828445927377295,14893000373165925000712,-9470083737072959908432,-15143937870010311812917,-5827480493231711806287,2902959959416988584203,1005346841970026360640,-10752829320900578073189,-24505694117157306408304,-30339142668523434641092,-27192237446663843664074,-21145744506065251576257,-18364177824295026319632,-21145744506065251576257,-27192237446663843664074,-30339142668523434641092,-24505694117157306408304,-10752829320900578073189,1005346841970026360640,2902959959416988584203,-595313392508003566483,3662840034435962272950,9528315777674120375852,10215959585582305199976,3741982044602602152705,-6079726178106559473714,-14367427703953432764285,-18703265254620957475234,-18703265254620957475234,-14367427703953432764285,-6079726178106559473714,3741982044602602152705,10215959585582305199976,9528315777674120375852,3662840034435962272950,-595313392508003566483,-573534312076091789312,-2084843413081293683092,-1305409684914570650580,2894028261850975050900,8479885156426329689380,12435049538828013215644,13703551168030214143749,13407717567102082894970,13095760023635305436200,13407717567102082894970,13703551168030214143749,12435049538828013215644,8479885156426329689380,2894028261850975050900,-1305409684914570650580,-2084843413081293683092,-573534312076091789312,1107517971055731467045,926486053002920430905,-1724923808494878555830,-5666117146167360522130,-8069340297121627141050,-7385372904164061911760,-4520870152938498171270,-1405161606749853592975,483192311831093528975,483192311831093528975,-1405161606749853592975,-4520870152938498171270,-7385372904164061911760,-8069340297121627141050,-5666117146167360522130,-1724923808494878555830,926486053002920430905,1107517971055731467045]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h47 : benchStep sparseNeighbors 171 v46 (38277148675260456929050657) 0 = v47 := by decide +kernel
private def v48 : Array Int := #[73312893442599061673182024,1840078170883815627841184,1840078170883815627841184,-11529311774491710782409157,-21498487211157059267398574,-11529311774491710782409157,4471445759663740448921903,4394399767564655973051314,4394399767564655973051314,4471445759663740448921903,132945321265721379985918,4065509890685916708774002,6477108088550666804855028,4065509890685916708774002,132945321265721379985918,-1223486083868845289132466,-3221005212523421285798366,-3859619583015358892639307,-3859619583015358892639307,-3221005212523421285798366,-1223486083868845289132466,716235377366895912109259,678171967874341774420938,-369312656439986084457621,-983849665911341088876644,-369312656439986084457621,678171967874341774420938,716235377366895912109259,-99808546190968514713549,546088434823042615082399,1427168117713558178177175,1879510805108136176549078,1879510805108136176549078,1427168117713558178177175,546088434823042615082399,-99808546190968514713549,-148946591461821216431705,-544624685362639423751410,-695227015494928814905090,-531268930378589731509380,-409240822147251056066340,-531268930378589731509380,-695227015494928814905090,-544624685362639423751410,-148946591461821216431705,126762200524782974571159,174498943608304794512374,-47900261817889169788619,-375972905572588577980270,-579104091159197243891043,-579104091159197243891043,-375972905572588577980270,-47900261817889169788619,174498943608304794512374,126762200524782974571159,-36696980481405334612823,59430206162425879099312,255185506095597944631256,392893704360808782241672,424901792678979714340716,420379331263062421335224,424901792678979714340716,392893704360808782241672,255185506095597944631256,59430206162425879099312,-36696980481405334612823,-15414987180437918914020,-93131547675803422121192,-142272930293071885694698,-99296008278854424261769,-6543717618493926404034,60099778912515592423507,60099778912515592423507,-6543717618493926404034,-99296008278854424261769,-142272930293071885694698,-93131547675803422121192,-15414987180437918914020,21980357967858434328503,41198596038707147833914,5765744587532826522770,-74305980165002599746886,-148471359491998755355758,-188728175499351079993612,-199750684953779494634638,-188728175499351079993612,-148471359491998755355758,-74305980165002599746886,5765744587532826522770,41198596038707147833914,21980357967858434328503,-9580377525149627442007,2913021280464401379069,41948022645110679438024,77294499985086866905523,84676465509475533496710,70490216083203004119196,56134563893637442118113,56134563893637442118113,70490216083203004119196,84676465509475533496710,77294499985086866905523,41948022645110679438024,2913021280464401379069,-9580377525149627442007,-1754607009333726739180,-15630131912615530459388,-28370093519014126193185,-21711113723146140269320,4029516504286744984620,33317459740489674961790,53335037313363007240949,60071653627035264745680,53335037313363007240949,33317459740489674961790,4029516504286744984620,-21711113723146140269320,-28370093519014126193185,-15630131912615530459388,-1754607009333726739180,3907422268695565384749,9451056088557267420540,5719935718024120160697,-10614312197503857212656,-29793668682950652418110,-42018225067679881557353,-46009704650324315150560,-46077137698197279804238,-46077137698197279804238,-46009704650324315150560,-42018225067679881557353,-29793668682950652418110,-10614312197503857212656,5719935718024120160697,9451056088557267420540,3907422268695565384749,-646152781530645351625,390144889445338141650,6609299706217524938650,13183293391479196951448,13832306229578206566415,7939449133850026429090,-530418535818247891630,-7193351061827630723570,-9624710751375562102578,-7193351061827630723570,-530418535818247891630,7939449133850026429090,13832306229578206566415,13183293391479196951448,6609299706217524938650,390144889445338141650,-646152781530645351625,352951740926828641593,-3275783562596532561189,-8129884191160304424897,-8205645528680101296560,-1677576632054117693610,8324724245194217592704,17348066195944311854658,23073590894024892396424,25581508295818628267170,25581508295818628267170,23073590894024892396424,17348066195944311854658,8324724245194217592704,-1677576632054117693610,-8205645528680101296560,-8129884191160304424897,-3275783562596532561189,352951740926828641593]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h48 : benchStep sparseNeighbors 171 v47 (111325963850145193373326728) 0 = v48 := by decide +kernel
private def v49 : Array Int := #[8465336226024248999158218,42125172627834107251215477,42125172627834107251215477,-10792563513044847217584173,-10589667672086478363033318,-10792563513044847217584173,-2936456794975416720597923,-13619335479183790114205484,-13619335479183790114205484,-2936456794975416720597923,4092464353957390582765073,8395274141506004428376490,9200580150470427578372018,8395274141506004428376490,4092464353957390582765073,-1693652546016462219282251,-575791143498210403048536,2108830861346476161857092,2108830861346476161857092,-575791143498210403048536,-1693652546016462219282251,-99034227362429414342678,-2124312022928755954019620,-4079623570754085138167126,-4698842868694417601095700,-4079623570754085138167126,-2124312022928755954019620,-99034227362429414342678,568752535365477887008543,1481915215906259111337323,1507962605492015935180324,1013006847944526393816268,1013006847944526393816268,1507962605492015935180324,1481915215906259111337323,568752535365477887008543,-343172087420520169381426,-271295036534260306244190,473489769404893890229895,1247134088447728661883510,1538275567140698402297310,1247134088447728661883510,473489769404893890229895,-271295036534260306244190,-343172087420520169381426,48285577827504122567158,-300093625859543011670007,-793246452365445295251468,-1035704801810816463511744,-1050305625315584473771093,-1050305625315584473771093,-1035704801810816463511744,-793246452365445295251468,-300093625859543011670007,48285577827504122567158,77645871830967512635259,284345191778405071286076,337353653741723976108272,150374405486751560537280,-88247899813892952274944,-188205039135403874253640,-88247899813892952274944,150374405486751560537280,337353653741723976108272,284345191778405071286076,77645871830967512635259,-66649574150643174571598,-87990351166249285765545,53647920725896204123491,276485222887839559671552,441399732682099829394756,510358324782933227067163,510358324782933227067163,441399732682099829394756,276485222887839559671552,53647920725896204123491,-87990351166249285765545,-66649574150643174571598,19116252613584002856956,-35939388375274999366846,-149269339464973213385315,-222303587981829838387222,-213707199969023492790395,-168041203174916137733614,-144987665386396090903984,-168041203174916137733614,-213707199969023492790395,-222303587981829838387222,-149269339464973213385315,-35939388375274999366846,19116252613584002856956,7508640326373578509004,51546373694896977505861,77090654649630976178771,40402655358257044425918,-37645647343935064131515,-109736008534384177531808,-148447389535891856404312,-148447389535891856404312,-109736008534384177531808,-37645647343935064131515,40402655358257044425918,77090654649630976178771,51546373694896977505861,7508640326373578509004,-11852031080512325096106,-21621064966451691414066,2625421810333673036426,54493964735015655504216,101765417761275401119240,124503305692324093133562,127927050995843790989981,126784927017606339109648,127927050995843790989981,124503305692324093133562,101765417761275401119240,54493964735015655504216,2625421810333673036426,-21621064966451691414066,-11852031080512325096106,7440441187138233471385,-757936339566708572822,-25370888442879524554591,-47139340586029395202055,-48542379120614901059204,-31047366490466769084800,-9166635309670357774052,4501786778673484205683,4501786778673484205683,-9166635309670357774052,-31047366490466769084800,-48542379120614901059204,-47139340586029395202055,-25370888442879524554591,-757936339566708572822,7440441187138233471385,1374735336471199606803,7915957528182875406228,12408900367665516952878,5664007295581775462936,-12638090741985186351134,-32837215615732045853316,-46860174556012596751311,-53586872445871884285412,-55377960928412564521276,-53586872445871884285412,-46860174556012596751311,-32837215615732045853316,-12638090741985186351134,5664007295581775462936,12408900367665516952878,7915957528182875406228,1374735336471199606803,-3921936344127177912814,-8032940342318782993279,-4481984495613770777449,9985132274482299771591,27134678337571519814007,37442244927318427156553,38807345737250888526588,35205804894117061506628,31837037376640327837446,31837037376640327837446,35205804894117061506628,38807345737250888526588,37442244927318427156553,27134678337571519814007,9985132274482299771591,-4481984495613770777449,-8032940342318782993279,-3921936344127177912814]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h49 : benchStep sparseNeighbors 171 v48 (4785179884256617743475850) 0 = v49 := by decide +kernel
private def v50 : Array Int := #[-134965504977194139185041783,29208277668727030669756204,29208277668727030669756204,14979712681588422053378752,35426547271210939838851640,14979712681588422053378752,-11924160496765242320648094,-20342169167314100408672390,-20342169167314100408672390,-11924160496765242320648094,3189373657015915085447780,-1729708051883122914857760,-6230460952662619047943804,-1729708051883122914857760,3189373657015915085447780,1293326960167994811354239,6698981217110567861529658,10350427570376195026294238,10350427570376195026294238,6698981217110567861529658,1293326960167994811354239,-1767296817673481174956005,-3458223666232912128322944,-2769145720338365467310172,-1915571722926165164987532,-2769145720338365467310172,-3458223666232912128322944,-1767296817673481174956005,768413864589049221369029,55563623436942037812274,-1988389671979433034919750,-3472087330423533346085414,-3472087330423533346085414,-1988389671979433034919750,55563623436942037812274,768413864589049221369029,45649450799178691661504,1087645355031122412272860,2136765619135481643393755,2446724362855733684240960,2419670622153341163857370,2446724362855733684240960,2136765619135481643393755,1087645355031122412272860,45649450799178691661504,-281274649670690597130098,-737729152972592600915578,-645875635571250354550494,-60801714155548608646820,422946289512729300369399,422946289512729300369399,-60801714155548608646820,-645875635571250354550494,-737729152972592600915578,-281274649670690597130098,177990844289016733516091,128849047100299517998628,-328487337346095911303076,-861960544678491345863576,-1172083003310020194537278,-1256390400693088397957748,-1172083003310020194537278,-861960544678491345863576,-328487337346095911303076,128849047100299517998628,177990844289016733516091,-27167615096972769640176,163780682344377400721067,438620789794916269527818,546764924685618238986182,467221650199691764477042,362276249954424001295737,362276249954424001295737,467221650199691764477042,546764924685618238986182,438620789794916269527818,163780682344377400721067,-27167615096972769640176,-43533948504647617923579,-156155983823753717180870,-175092096789569898791433,-30086387805938962086264,180158508534874171282149,334879794039337438831420,387739464144250465858474,334879794039337438831420,180158508534874171282149,-30086387805938962086264,-175092096789569898791433,-156155983823753717180870,-43533948504647617923579,37189530261516963852645,48780516058195539800245,-36140312241744862279740,-175868537644816083101825,-279075417673380970030705,-315411083335598666936293,-316500288618138132474089,-316500288618138132474089,-315411083335598666936293,-279075417673380970030705,-175868537644816083101825,-36140312241744862279740,48780516058195539800245,37189530261516963852645,-7429919792506588006499,23699579968645670827772,88999699084182998018136,126202429872852798499096,102164532830580058788177,42096811078662823587046,-11560013891342475261279,-32037103522749162417296,-11560013891342475261279,42096811078662823587046,102164532830580058788177,126202429872852798499096,88999699084182998018136,23699579968645670827772,-7429919792506588006499,-3319274555424958655897,-31078685406856915234272,-48820012418466829736703,-23767964464548507961351,32597369062077660132151,88862318851569592814919,125437729974490118207703,141082296108168807724572,141082296108168807724572,125437729974490118207703,88862318851569592814919,32597369062077660132151,-23767964464548507961351,-48820012418466829736703,-31078685406856915234272,-3319274555424958655897,3401522028875147971520,7951215713775687687516,-7045712179813053264107,-35619608791174769569304,-58278004761904619681079,-62838420244510137563308,-52624939230373106964364,-39860141744664645496882,-34496096581116144484566,-39860141744664645496882,-52624939230373106964364,-62838420244510137563308,-58278004761904619681079,-35619608791174769569304,-7045712179813053264107,7951215713775687687516,3401522028875147971520,-6658205005847583386476,886772024913126322768,22277049828011909137418,40725601505205041452372,40453293755397316039946,20466717717105176136145,-7049340350309153941446,-29802663887993264672689,-41921991103527059462614,-41921991103527059462614,-29802663887993264672689,-7049340350309153941446,20466717717105176136145,40453293755397316039946,40725601505205041452372,22277049828011909137418,886772024913126322768,-6658205005847583386476]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h50 : benchStep sparseNeighbors 171 v49 (-219215850232862353687472737) 0 = v50 := by decide +kernel
private def v51 : Array Int := #[-116258732398381756355345439,-55350967355667746623055187,-55350967355667746623055187,32368495275858627779287360,47691642366002704628925132,32368495275858627779287360,-3902790880592886184703618,10179761284174277200108344,10179761284174277200108344,-3902790880592886184703618,-5661560371369802562621957,-18258008172239283803992612,-23442899297642056594471824,-18258008172239283803992612,-5661560371369802562621957,4662834390220089643698489,6876050749105704412605381,4404522339676490292724628,4404522339676490292724628,6876050749105704412605381,4662834390220089643698489,-1340919218038926057787402,1523039590724225033510244,6215136395924719213508256,8218389039228592425797304,6215136395924719213508256,1523039590724225033510244,-1340919218038926057787402,-578438388406238033209367,-3221085317130173061163055,-5060403111566653576271541,-5278799460658422165204538,-5278799460658422165204538,-5060403111566653576271541,-3221085317130173061163055,-578438388406238033209367,837055416976888435596213,1622787769416808638770490,894866319617566136209030,-541896185756962882031460,-1204833356110140722950110,-541896185756962882031460,894866319617566136209030,1622787769416808638770490,837055416976888435596213,-385239810784097657739355,6506230342563758949324,1235432225013875588937565,2326517087944182733052766,2800066156363146947325883,2800066156363146947325883,2326517087944182733052766,1235432225013875588937565,6506230342563758949324,-385239810784097657739355,-15812535322986448050579,-567098823561068705583776,-1131330571641500274817020,-1193261115497605065574444,-926708469860283286325966,-773720927685733785744284,-926708469860283286325966,-1193261115497605065574444,-1131330571641500274817020,-567098823561068705583776,-15812535322986448050579,142081594304992799132709,387044985473936135430058,305728832188690385525104,-134533321301044013965907,-609964070774257690005366,-876356245665404922032353,-876356245665404922032353,-609964070774257690005366,-134533321301044013965907,305728832188690385525104,387044985473936135430058,142081594304992799132709,-97353552601013983168156,-69372774230362208113616,204150250623040045600186,535508170907641727872186,724293480109728843241382,765484500879503603503020,761311510751246615306136,765484500879503603503020,724293480109728843241382,535508170907641727872186,204150250623040045600186,-69372774230362208113616,-97353552601013983168156,21516227729687004697939,-85941435255800564685636,-243133973242908362756651,-292027251807201835900869,-196946156342236658467010,-50000606529987144065458,47110768815759467600937,47110768815759467600937,-50000606529987144065458,-196946156342236658467010,-292027251807201835900869,-243133973242908362756651,-85941435255800564685636,21516227729687004697939,26491150267880760790248,87641127786065168693552,89954236774933809149319,-12015213374268736404452,-165185026453034178099318,-289581933243682342417478,-355331638315164212308357,-373956012802623600021592,-355331638315164212308357,-289581933243682342417478,-165185026453034178099318,-12015213374268736404452,89954236774933809149319,87641127786065168693552,26491150267880760790248,-27155867456712667581735,-34964123263790071147918,15187308210435422816874,105081872047567237662297,172344892084039184896454,186833083470927416187405,167996331172020996404012,148566670342786498272252,148566670342786498272252,167996331172020996404012,186833083470927416187405,172344892084039184896454,105081872047567237662297,15187308210435422816874,-34964123263790071147918,-27155867456712667581735,-1139491822583728032089,-14878328260294743722570,-44564439569505876262973,-56732798564130653150922,-28708612965653262785721,23974121288165548496326,74749482598582509348297,107674335279649350348042,118600326519954205530152,107674335279649350348042,74749482598582509348297,23974121288165548496326,-28708612965653262785721,-56732798564130653150922,-44564439569505876262973,-14878328260294743722570,-1139491822583728032089,4288294053788274294288,26971582564815161409978,42517877064080802198549,20065022612421402343953,-32705294330769171661866,-87712471601326595145887,-124799305645771333064216,-141456412428873965865306,-146080893317301114116751,-146080893317301114116751,-141456412428873965865306,-124799305645771333064216,-87712471601326595145887,-32705294330769171661866,20065022612421402343953,42517877064080802198549,26971582564815161409978,4288294053788274294288]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h51 : benchStep sparseNeighbors 171 v50 (-174675287735835817694857847) 0 = v51 := by decide +kernel
private def v52 : Array Int := #[138787331024999205245082302,-91549562112188170570188134,-91549562112188170570188134,-1382354586083650978725329,-25605421591269683287318966,-1382354586083650978725329,18628688016423818612781135,44636200575561383025152782,44636200575561383025152782,18628688016423818612781135,-10621913913506375932392360,-11546916176648273436359046,-7347449096777032622319280,-11546916176648273436359046,-10621913913506375932392360,1396610750421200825706266,-7114035827063562183172952,-15986808945945834053828867,-15986808945945834053828867,-7114035827063562183172952,1396610750421200825706266,2386350275407903582836311,8131613888514760574590128,10682799146509936423161478,10681718549885574682056692,10682799146509936423161478,8131613888514760574590128,2386350275407903582836311,-2102161348775402044583754,-2939067038253217858778546,-408738657279047725171523,2347593321061132292847911,2347593321061132292847911,-408738657279047725171523,-2939067038253217858778546,-2102161348775402044583754,665615800569036706771092,-825663513585517174680290,-3638647532078922558705235,-5522586364410320647838510,-6041258980104476199820230,-5522586364410320647838510,-3638647532078922558705235,-825663513585517174680290,665615800569036706771092,260650288435397040911182,1611606205420906025164117,2526085720182015926590146,2268498929879737438540608,1679424304894209003326829,1679424304894209003326829,2268498929879737438540608,2526085720182015926590146,1611606205420906025164117,260650288435397040911182,-423212054566237428760364,-833102869743394100702468,-347225972814588051712134,759412879380973056876072,1673280884684328217022202,1994002881674917477935128,1673280884684328217022202,759412879380973056876072,-347225972814588051712134,-833102869743394100702468,-423212054566237428760364,204506123319573496097707,-323455997694131489972,-706259309498995085464273,-1369025274707302073758158,-1641081171335104841154268,-1659953702354929465298813,-1659953702354929465298813,-1641081171335104841154268,-1369025274707302073758158,-706259309498995085464273,-323455997694131489972,204506123319573496097707,8283612548517031031396,306847869302246069552510,623747989289795842056212,610665833470976766032886,309548516839619824871465,-3605163292914829954722,-127521951940283701856792,-3605163292914829954722,309548516839619824871465,610665833470976766032886,623747989289795842056212,306847869302246069552510,8283612548517031031396,-69162709802868618369992,-210748707783598571497613,-165252187269659490355068,122378052118233837744941,463006832983465070630445,695029021903908701152494,794618522798734730014686,794618522798734730014686,695029021903908701152494,463006832983465070630445,122378052118233837744941,-165252187269659490355068,-210748707783598571497613,-69162709802868618369992,47037364795249434661838,32243364463346361620826,-133180313828909834674016,-332965250596604145048768,-431392579212422972105950,-412634012997473780348726,-349864782245726124227327,-319308398313236492870336,-349864782245726124227327,-412634012997473780348726,-431392579212422972105950,-332965250596604145048768,-133180313828909834674016,32243364463346361620826,47037364795249434661838,-24490793078787782112329,42720950977868064733396,146415875211139614943355,180029812165355764521552,109980224013704025056537,-15702132553908281371707,-127089999866900780569839,-186449987803376761775491,-186449987803376761775491,-127089999866900780569839,-15702132553908281371707,109980224013704025056537,180029812165355764521552,146415875211139614943355,42720950977868064733396,-24490793078787782112329,-10774319098403975600039,-38334462483696379416188,-28805042201277840662034,34355856004495752112564,124250320923545551096402,192707067940797919436332,220222153136118012506263,222375504887169129572656,220320224610269469007086,222375504887169129572656,220222153136118012506263,192707067940797919436332,124250320923545551096402,34355856004495752112564,-28805042201277840662034,-38334462483696379416188,-10774319098403975600039,25832090742231433377889,30788351034990604738178,-12406162652564056231612,-91484655400324898877212,-153088860518689108738577,-162239091654028219015477,-130445280143452503166570,-88456381084840587484628,-61262643946571524103863,-61262643946571524103863,-88456381084840587484628,-130445280143452503166570,-162239091654028219015477,-153088860518689108738577,-91484655400324898877212,-12406162652564056231612,30788351034990604738178,25832090742231433377889]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h52 : benchStep sparseNeighbors 171 v51 (249489265736334698491192676) 0 = v52 := by decide +kernel
private def v53 : Array Int := #[278877788409347407272473936,20249992735457700408849873,20249992735457700408849873,-53890095111472652219573183,-96591432245420877047521362,-53890095111472652219573183,21085015899323082677676047,17382747141206561313211296,17382747141206561313211296,21085015899323082677676047,1364346763133183818955403,22194680808692396846220458,34204950905934551069929738,22194680808692396846220458,1364346763133183818955403,-7217985576647273958138873,-17944615250654585599122401,-20630692350039191190461975,-20630692350039191190461975,-17944615250654585599122401,-7217985576647273958138873,4486996251907341496934094,4003918649743213064581034,-2348657670826976412678611,-5912832956749530675638956,-2348657670826976412678611,4003918649743213064581034,4486996251907341496934094,-712764475861794743851433,3542753112203774654285637,9061705421343368225277226,11739527015662798825235818,11739527015662798825235818,9061705421343368225277226,3542753112203774654285637,-712764475861794743851433,-1055568368504616153188745,-3876568192935583803542180,-4901470923466350041338115,-3793128613627367748981640,-2991137476909958703327540,-3793128613627367748981640,-4901470923466350041338115,-3876568192935583803542180,-1055568368504616153188745,1020907081680311202472377,1446359453042950347177528,-172019003797411264516862,-2523030107347717002728496,-3948638343381604710833973,-3948638343381604710833973,-2523030107347717002728496,-172019003797411264516862,1446359453042950347177528,1020907081680311202472377,-368269913986117695183551,395235700978788368648556,1988717351034203748705436,3110533115889086615528396,3400304122139802670225556,3385502974447215510100436,3400304122139802670225556,3110533115889086615528396,1988717351034203748705436,395235700978788368648556,-368269913986117695183551,-108404028713168459666430,-827472251897011207220676,-1315263750502205749573634,-1014939223957118330550252,-290341859450225270241954,235121777436012856692735,235121777436012856692735,-290341859450225270241954,-1014939223957118330550252,-1315263750502205749573634,-827472251897011207220676,-108404028713168459666430,231442575035352375782612,460213374106934175842662,168056802125107966021024,-556603192975182583919368,-1245009920976971207051323,-1629360764088054752271228,-1737880685698219130477698,-1629360764088054752271228,-1245009920976971207051323,-556603192975182583919368,168056802125107966021024,460213374106934175842662,231442575035352375782612,-123184365976485744183553,-20220364587328481194344,376079638501163198133266,767810638665551071209757,893594832122842377347110,801069914085704890985821,689347248910482282258003,689347248910482282258003,801069914085704890985821,893594832122842377347110,767810638665551071209757,376079638501163198133266,-20220364587328481194344,-123184365976485744183553,-18689187440441974128099,-176917540431119910203032,-350277093810020465815716,-317436992013698669812004,-65936287032583273337278,233986361008415613508116,444165145721655615602788,516607505499263688023736,444165145721655615602788,233986361008415613508116,-65936287032583273337278,-317436992013698669812004,-350277093810020465815716,-176917540431119910203032,-18689187440441974128099,40649534191017144379007,134066306705973409035468,127364627580878267652288,-51143288272629036513926,-283072761333236163472139,-448207146986177576025383,-522053257577197805644332,-540017438731801560863251,-540017438731801560863251,-522053257577197805644332,-448207146986177576025383,-283072761333236163472139,-51143288272629036513926,127364627580878267652288,134066306705973409035468,40649534191017144379007,-6204813785262123412450,-2967015018174985134440,81267401656918097264303,177317450179749082283486,201745007951636133372931,146066193721978585105448,53388779178864896416244,-22716634955302172420472,-50674253725558312613396,-22716634955302172420472,53388779178864896416244,146066193721978585105448,201745007951636133372931,177317450179749082283486,81267401656918097264303,-2967015018174985134440,-6204813785262123412450,20014031936586629138139,-35682853492432977869950,-127835809050308514217256,-159944209368035253519659,-95117570126311814683723,33423248202201858627587,162233748338047125442490,250889733933263114808486,292976704466026486991251,292976704466026486991251,250889733933263114808486,162233748338047125442490,33423248202201858627587,-95117570126311814683723,-159944209368035253519659,-127835809050308514217256,-35682853492432977869950,20014031936586629138139]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h53 : benchStep sparseNeighbors 171 v52 (461976912633723748412850204) 0 = v53 := by decide +kernel
private def v54 : Array Int := #[-829646114010946068245079,148646253787911578414229264,148646253787911578414229264,-37873676469433532647784146,-32514710469616780995024028,-37873676469433532647784146,-12948320398440510241186026,-55614132601736937360057006,-55614132601736937360057006,-12948320398440510241186026,18117095880713619966635231,35461753108903602090188108,37893471199719533937939558,35461753108903602090188108,18117095880713619966635231,-8089353585870847218651870,-2634389375944647831522564,9562833486356664038248253,9562833486356664038248253,-2634389375944647831522564,-8089353585870847218651870,-384078290562080983123635,-10419803712674351593442928,-19682989470693927350129254,-22479646010406737555809536,-19682989470693927350129254,-10419803712674351593442928,-384078290562080983123635,3097612802670916194488806,8061816730730194198060626,8242941569689092341104123,5755475718892333509886297,5755475718892333509886297,8242941569689092341104123,8061816730730194198060626,3097612802670916194488806,-2122066134074116997743708,-1852710206383447201431990,2239712615839063059793685,6436955585900536592284920,7995520117307652730840410,6436955585900536592284920,2239712615839063059793685,-1852710206383447201431990,-2122066134074116997743708,417756871531004867453788,-1699295431544307901421418,-4755459303783410136197431,-6304419646243844479916638,-6470127444679629985545657,-6470127444679629985545657,-6304419646243844479916638,-4755459303783410136197431,-1699295431544307901421418,417756871531004867453788,480266502048919904233827,1944977969372130646377480,2449906291654089986713732,1388691278621534550893428,-30852442407232001482856,-626424887611578367831364,-30852442407232001482856,1388691278621534550893428,2449906291654089986713732,1944977969372130646377480,480266502048919904233827,-504086216740842350778953,-768431815990661393911373,152995185308787961684720,1692031743018705553447553,2856649106442757852573884,3363345564786531884027847,3363345564786531884027847,2856649106442757852573884,1692031743018705553447553,152995185308787961684720,-768431815990661393911373,-504086216740842350778953,208404614829951490798335,-180517629535884608144548,-1095235544100751095527993,-1745750622522793872597318,-1796580294262033668649871,-1547693525693215577834416,-1409783475483119226640980,-1547693525693215577834416,-1796580294262033668649871,-1745750622522793872597318,-1095235544100751095527993,-180517629535884608144548,208404614829951490798335,15615482576462010257137,417356587425823629556239,708146364486545596251379,497754800727649014432750,-64682487225065488604275,-613277097301630070606534,-916051635569167405878578,-916051635569167405878578,-613277097301630070606534,-64682487225065488604275,497754800727649014432750,708146364486545596251379,417356587425823629556239,15615482576462010257137,-125386065510615100972110,-250940077527424988633956,-62273919222734631937752,393460846718245330203964,846674931463696652755457,1102633200334244228928726,1178940333194867108268093,1186989911800672673995080,1178940333194867108268093,1102633200334244228928726,846674931463696652755457,393460846718245330203964,-62273919222734631937752,-250940077527424988633956,-125386065510615100972110,106205290462094326360479,50707820539076639830027,-185686763971128823949417,-444359761444691815791154,-534912512631473837210212,-437620972033758147423941,-279400934764345183781958,-174688933768940547914927,-174688933768940547914927,-279400934764345183781958,-437620972033758147423941,-534912512631473837210212,-444359761444691815791154,-185686763971128823949417,50707820539076639830027,106205290462094326360479,22013697616995810512756,86259766225905035179122,148001351030082006099887,104171969422456393572214,-72526727628247488653267,-280489124648663725638270,-433787363525388728733763,-515489732456403180904998,-539514738442154492584944,-515489732456403180904998,-433787363525388728733763,-280489124648663725638270,-72526727628247488653267,104171969422456393572214,148001351030082006099887,86259766225905035179122,22013697616995810512756,-41887667277695101282400,-116993605917158993626007,-117326676221725119259746,35631472660046850646810,252541496965551820764345,414927379885350029237146,483767955036308454957765,485882597027636336429513,470475549718429116765869,470475549718429116765869,485882597027636336429513,483767955036308454957765,414927379885350029237146,252541496965551820764345,35631472660046850646810,-117326676221725119259746,-116993605917158993626007,-41887667277695101282400]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h54 : benchStep sparseNeighbors 171 v53 (-41329631584926346885944825) 0 = v54 := by decide +kernel
private def v55 : Array Int := #[-367144402026611353237690443,77428220734850318703176011,77428220734850318703176011,47569090318117349817962204,110316889433482216812776224,47569090318117349817962204,-39908960081553247951017813,-65595615630604625215923540,-65595615630604625215923540,-39908960081553247951017813,11789689748647596798827648,-5623441809332277489942554,-21179092012953342463241290,-5623441809332277489942554,11789689748647596798827648,4678824501532539558546104,24949535706734759932847540,38121032937934487328914565,38121032937934487328914565,24949535706734759932847540,4678824501532539558546104,-7349727765144088419545366,-14486052422652216844262574,-11972588324087647091536355,-8729360530889859603989408,-11972588324087647091536355,-14486052422652216844262574,-7349727765144088419545366,3702962099710549015761293,923674778579191817388061,-7608832532006151583546654,-13731742489311049731823040,-13731742489311049731823040,-7608832532006151583546654,923674778579191817388061,3702962099710549015761293,-36635963725834040910814,4822321279838338416980560,9829124729909121313903610,11459102930804667176162220,11444607720226480233251120,11459102930804667176162220,9829124729909121313903610,4822321279838338416980560,-36635963725834040910814,-1396117094197374348553819,-3917594511683748834828129,-3778115098056911985369201,-1191079710509137920253911,1000651282265904488348815,1000651282265904488348815,-1191079710509137920253911,-3778115098056911985369201,-3917594511683748834828129,-1396117094197374348553819,1090216808171631769140942,1033197603007833424753276,-1276058559006559325215668,-4092144251318933224861756,-5792286028684228545798500,-6275268644600660206001332,-5792286028684228545798500,-4092144251318933224861756,-1276058559006559325215668,1033197603007833424753276,1090216808171631769140942,-260278328647674607023759,798400266352360457844533,2477498021430719824502081,3305910945242342810618575,3068942324064290740401685,2605240340034144562812115,2605240340034144562812115,3068942324064290740401685,3305910945242342810618575,2477498021430719824502081,798400266352360457844533,-260278328647674607023759,-251631776274441319110125,-1033846010089934123612366,-1335803717526357302284390,-613716596532707723217116,577277116718758396378894,1484302168613339364825768,1799200807048297800629706,1484302168613339364825768,577277116718758396378894,-613716596532707723217116,-1335803717526357302284390,-1033846010089934123612366,-251631776274441319110125,249435059217735030748508,438434835606914868590595,-29454857987652361417340,-957386511180122877518786,-1708545081560867715736790,-2043434409220370803770321,-2120875489051592498697335,-2120875489051592498697335,-2043434409220370803770321,-1708545081560867715736790,-957386511180122877518786,-29454857987652361417340,438434835606914868590595,249435059217735030748508,-78411483949792012186313,110333141836883722784124,637977195687368927637055,1011029903378990978500468,956632875889841100327012,630633773333764870606842,306204510730833694741809,176399527713518308949176,306204510730833694741809,630633773333764870606842,956632875889841100327012,1011029903378990978500468,637977195687368927637055,110333141836883722784124,-78411483949792012186313,33595218871362384549795,-221546499291087545915995,-454692617203236396860734,-357767107312883057974470,5139192426580805452789,420718196228069406319980,719986531744620732219190,856835905563696377076346,856835905563696377076346,719986531744620732219190,420718196228069406319980,5139192426580805452789,-357767107312883057974470,-454692617203236396860734,-221546499291087545915995,33595218871362384549795,33583783493145266631194,92607877509364669917396,-26242411345369023980990,-266398932388387450882796,-488120552451471135065931,-580152240897209717826272,-543350211839225446361889,-471033823754763499820210,-439406233013829224108112,-471033823754763499820210,-543350211839225446361889,-580152240897209717826272,-488120552451471135065931,-266398932388387450882796,-26242411345369023980990,92607877509364669917396,33583783493145266631194,-94979908300163183113251,-50940879656519374850268,152898983998874898299812,387388141196365101176700,482204094339605784802903,383293599724949061430573,186533488738933911294626,4966408772945662084873,-98646324152492220294560,-98646324152492220294560,4966408772945662084873,186533488738933911294626,383293599724949061430573,482204094339605784802903,387388141196365101176700,152898983998874898299812,-50940879656519374850268,-94979908300163183113251]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h55 : benchStep sparseNeighbors 171 v54 (-664436909602434510066148971) 0 = v55 := by decide +kernel
private def v56 : Array Int := #[-246554750882157114319383232,-131830201540161467903776004,-131830201540161467903776004,82240534456174662349010882,118803390844726086610429350,82240534456174662349010882,-11860277373171956089076242,25578870217156073510613231,25578870217156073510613231,-11860277373171956089076242,-15904041682618225949566723,-51823409331794371569592890,-66196049004004830753903058,-51823409331794371569592890,-15904041682618225949566723,14903445267586051467867248,22507464632042482260546834,15566085967406120613052498,15566085967406120613052498,22507464632042482260546834,14903445267586051467867248,-5180591042829936452567116,3620886365608604214153330,18514580669809969498140429,24833404249071581011110340,18514580669809969498140429,3620886365608604214153330,-5180591042829936452567116,-1640367670452392226087559,-11090204610344448100709131,-17978480796757933360168078,-19138813225263560601482117,-19138813225263560601482117,-17978480796757933360168078,-11090204610344448100709131,-1640367670452392226087559,3211571773667764249359905,6723416034732367285944820,4627071648649995921361075,-257270999424833200120060,-2543976552480956134624010,-257270999424833200120060,4627071648649995921361075,6723416034732367285944820,3211571773667764249359905,-1830816064230117681844725,-631407832140507858315666,4174568977229080425724706,8626333564919619222385188,10645727549503025225708412,10645727549503025225708412,8626333564919619222385188,4174568977229080425724706,-631407832140507858315666,-1830816064230117681844725,175202446515144927020231,-2223655068932970457110060,-4971247291378697985185154,-5662686126950204225617020,-4883658660064391559554384,-4372788812768358989275140,-4883658660064391559554384,-5662686126950204225617020,-4971247291378697985185154,-2223655068932970457110060,175202446515144927020231,603139288159616784262984,1970984376346218985475784,1911929941536912342499210,141798055355568687988120,-1911699709394576636024904,-3109869033524816283130558,-3109869033524816283130558,-1911699709394576636024904,141798055355568687988120,1911929941536912342499210,1970984376346218985475784,603139288159616784262984,-606254443912958831297022,-640333578476850263400486,641494311992663196581006,2358950773124473135959584,3493459350606026673121801,3886350689593528197754744,3937334039191782857881096,3886350689593528197754744,3493459350606026673121801,2358950773124473135959584,641494311992663196581006,-640333578476850263400486,-606254443912958831297022,218724717219565260078281,-317187247610040122970144,-1239594304123139528687424,-1719857474338753023828156,-1449993750990837037193475,-831003001215763887880812,-398202884165974133321197,-398202884165974133321197,-831003001215763887880812,-1449993750990837037193475,-1719857474338753023828156,-1239594304123139528687424,-317187247610040122970144,218724717219565260078281,171816920634893592166432,571196490067902872013116,717883298319017753622643,255140787523132536506260,-598410527373584532375497,-1348437376187873585899120,-1780454159916363013616102,-1915670145514124853758360,-1780454159916363013616102,-1348437376187873585899120,-598410527373584532375497,255140787523132536506260,717883298319017753622643,571196490067902872013116,171816920634893592166432,-173766322238369621553718,-322810274280786655776722,-123644612813474428333072,444934189449845728780851,962341074835337574280787,1188889920658372344417672,1200008350262375402562878,1148986418984076389058199,1148986418984076389058199,1200008350262375402562878,1188889920658372344417672,962341074835337574280787,444934189449845728780851,-123644612813474428333072,-322810274280786655776722,-173766322238369621553718,-19717691575955503496328,-78651803929593395266452,-309743046178106724265617,-457230452776988727902522,-333681394107344574997273,-35786287172163396929852,281018560832596494272187,500386077075715880615848,574311515312881313923152,500386077075715880615848,281018560832596494272187,-35786287172163396929852,-333681394107344574997273,-457230452776988727902522,-309743046178106724265617,-78651803929593395266452,-19717691575955503496328,-17357096163374108219074,184110736701221651735151,402812727703841372262838,342461734604724208238929,16162256081455576658546,-399535210270141156794674,-735242444238540440672715,-926496871007547255182033,-1004119972148139282138009,-1004119972148139282138009,-926496871007547255182033,-735242444238540440672715,-399535210270141156794674,16162256081455576658546,342461734604724208238929,402812727703841372262838,184110736701221651735151,-17357096163374108219074]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h56 : benchStep sparseNeighbors 171 v55 (-401411192351857751725735254) 0 = v56 := by decide +kernel
private def v57 : Array Int := #[247142812552604109984359848,-177341027121417833263719004,-177341027121417833263719004,691782148548736128190335,-48021593733661464088303782,691782148548736128190335,40091953658918138340464500,96743059809085664057481273,96743059809085664057481273,40091953658918138340464500,-26272776805337793930255050,-30307947243190336408333460,-21356906294464354891854322,-30307947243190336408333460,-26272776805337793930255050,5043718272202924072566325,-15122452744001851725946108,-36597922817469048940645847,-36597922817469048940645847,-15122452744001851725946108,5043718272202924072566325,5793759352397815355223888,21676214119506185313110186,29410547192107294137212807,29883706823905059019421620,29410547192107294137212807,21676214119506185313110186,5793759352397815355223888,-6335807844774253017971522,-9828065461049294617363528,-3723750150964272268656474,3429443344954267212856504,3429443344954267212856504,-3723750150964272268656474,-9828065461049294617363528,-6335807844774253017971522,2620824467909349519696870,-1348767713390507588666670,-9801637829646147726942555,-15762137811429809726819530,-17500713350370737151787530,-15762137811429809726819530,-9801637829646147726942555,-1348767713390507588666670,2620824467909349519696870,531711319109430860954410,5083838361087425836889492,8711479997832572360573243,8643752388942672587502729,7214366089684104564520006,7214366089684104564520006,8643752388942672587502729,8711479997832572360573243,5083838361087425836889492,531711319109430860954410,-1480347468657252369216017,-3375354423351047270350320,-2289452053902121084830710,1176094936666602155333572,4215017431784688314045978,5304399711827634766046940,4215017431784688314045978,1176094936666602155333572,-2289452053902121084830710,-3375354423351047270350320,-1480347468657252369216017,899598800471554817798507,467777340794516529852885,-2081674843492744436290720,-4781293062456066695246483,-6134605724984288509437297,-6454331486966832412349146,-6454331486966832412349146,-6134605724984288509437297,-4781293062456066695246483,-2081674843492744436290720,467777340794516529852885,899598800471554817798507,-135656820707708342029365,1052581980852360483365184,2642079734068861648018512,3018830434161580839168506,2194403056472392460603257,1180018761496678590645426,756557543805475562605978,1180018761496678590645426,2194403056472392460603257,3018830434161580839168506,2642079734068861648018512,1052581980852360483365184,-135656820707708342029365,-180428280820202490087618,-978377820906462737670892,-1062859902590829923488877,-32412709847292229209546,1354701744614524779097800,2402721868938507100846651,2898354537973085167059369,2898354537973085167059369,2402721868938507100846651,1354701744614524779097800,-32412709847292229209546,-1062859902590829923488877,-978377820906462737670892,-180428280820202490087618,293344610768311854760957,344782801469175398787418,-409154697505772942690413,-1432703743231276028206796,-2111916818500621191716032,-2270963168575800724085336,-2144318637837284669238412,-2059341250196521515758200,-2144318637837284669238412,-2270963168575800724085336,-2111916818500621191716032,-1432703743231276028206796,-409154697505772942690413,344782801469175398787418,293344610768311854760957,-249362849151441962373070,57207625543252294760689,644230204600884246471749,1020808700979680133176823,921086688978258105402161,460733795196687955911383,-9610558553475491151316,-272431943795438881214385,-272431943795438881214385,-9610558553475491151316,460733795196687955911383,921086688978258105402161,1020808700979680133176823,644230204600884246471749,57207625543252294760689,-249362849151441962373070,-85664485630115473304093,-239113869868155481094396,-237062681492277626777001,36489127037099786082364,530885570147345598093136,963790507710280240505984,1191758745578212534811798,1273708002236243062496374,1290505047823305975072076,1273708002236243062496374,1191758745578212534811798,963790507710280240505984,530885570147345598093136,36489127037099786082364,-237062681492277626777001,-239113869868155481094396,-85664485630115473304093,164393045125266148238823,287086136034918365280984,138177621198245740442011,-347998515169798503246755,-847985322549750251455540,-1088547869436592835941294,-1080799807617255314634372,-957957778478367347922689,-855919250767089342781042,-855919250767089342781042,-957957778478367347922689,-1080799807617255314634372,-1088547869436592835941294,-847985322549750251455540,-347998515169798503246755,138177621198245740442011,287086136034918365280984,164393045125266148238823]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h57 : benchStep sparseNeighbors 171 v56 (510803215632927045791911856) 0 = v57 := by decide +kernel
private def v58 : Array Int := #[411090753217598181504600231,22471973846073548760527397,22471973846073548760527397,-88527607387075494954077013,-159812370327566866156094792,-88527607387075494954077013,40854117909106269847083098,37840348345236383137644544,37840348345236383137644544,40854117909106269847083098,-294728056071125721248743,37484954806730752909244446,59674379496852557417003932,37484954806730752909244446,-294728056071125721248743,-13925256077435644987867084,-37048167282180775756345039,-44090975083113238810145310,-44090975083113238810145310,-37048167282180775756345039,-13925256077435644987867084,10556059085885561750341461,11573756460692614953036910,-454761424069661389860119,-7515864560814975181153072,-454761424069661389860119,11573756460692614953036910,10556059085885561750341461,-2762249354132637331109440,6260009933128820066096853,19124363554442494592053884,25737096048201801222227397,25737096048201801222227397,19124363554442494592053884,6260009933128820066096853,-2762249354132637331109440,-2069025877967903908794290,-9549368308640347645118000,-13307488750058639253430230,-11738539507400112782507320,-10236656753582875898886040,-11738539507400112782507320,-13307488750058639253430230,-9549368308640347645118000,-2069025877967903908794290,2848960936988475717020025,4850441594207676797376823,1463828089757924179285858,-4246817185107990059289286,-7885315539561446646491407,-7885315539561446646491407,-4246817185107990059289286,1463828089757924179285858,4850441594207676797376823,2848960936988475717020025,-1476266962975545061744518,231852654939255337359340,4733090966286741950908784,8364898977217456972607460,9749675915169893151616804,9950104069003920932433676,9749675915169893151616804,8364898977217456972607460,4733090966286741950908784,231852654939255337359340,-1476266962975545061744518,-95644967718083698027313,-2343116220108267126674854,-4317412030684276033387610,-4116404195078578575453392,-2470090363002537586967396,-1132943763036643688442121,-1132943763036643688442121,-2470090363002537586967396,-4116404195078578575453392,-4317412030684276033387610,-2343116220108267126674854,-95644967718083698027313,793374679597250073405181,1832561331129931992480770,1362242299877591263397432,-704196080640324473027180,-2959625978229063894925397,-4336900204761660630671188,-4751916374994137309288702,-4336900204761660630671188,-2959625978229063894925397,-704196080640324473027180,1362242299877591263397432,1832561331129931992480770,793374679597250073405181,-475907229376683826151882,-390734919302977816143671,842012743430418193606049,2408131448522240122873113,3200662662648766255607500,3212196294143595604082104,3033992824179940236160812,3033992824179940236160812,3212196294143595604082104,3200662662648766255607500,2408131448522240122873113,842012743430418193606049,-390734919302977816143671,-475907229376683826151882,-27800702959216758912581,-573178358319989774455528,-1464119759678828910930575,-1674448738486578048525884,-999557392864898141090334,-47688606141661516249926,688729485790355655696783,963207912680723233213144,688729485790355655696783,-47688606141661516249926,-999557392864898141090334,-1674448738486578048525884,-1464119759678828910930575,-573178358319989774455528,-27800702959216758912581,25773880813293195123157,556818216326496429775657,813070876031157043339880,290833150026538765152201,-568401987697903292235502,-1315854603363146526232741,-1761513207197380721318578,-1921489340323171519793863,-1921489340323171519793863,-1761513207197380721318578,-1315854603363146526232741,-568401987697903292235502,290833150026538765152201,813070876031157043339880,556818216326496429775657,25773880813293195123157,-36997537859412929947659,-89618633497418661970480,288992193341528083415662,762877956516083596262412,1005641832718975177770498,935117122846656043642812,649864160494113105205364,386344261807147446814442,290713615347429677001894,386344261807147446814442,649864160494113105205364,935117122846656043642812,1005641832718975177770498,762877956516083596262412,288992193341528083415662,-89618633497418661970480,-36997537859412929947659,201421650404802891976891,-22207689174759065717655,-537088930495313245837168,-910381255806682351708166,-869171687421945955012549,-434109052309379727490792,109043605373532591453799,528747689430110939892758,750336020814092346864719,750336020814092346864719,528747689430110939892758,109043605373532591453799,-434109052309379727490792,-869171687421945955012549,-910381255806682351708166,-537088930495313245837168,-22207689174759065717655,201421650404802891976891]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h58 : benchStep sparseNeighbors 171 v57 (765772807460433848032038239) 0 = v58 := by decide +kernel
private def v59 : Array Int := #[24960053300817682233305409,185222749349029369154955823,185222749349029369154955823,-58645930227150664410839753,-56430570391531126111810144,-58645930227150664410839753,-13497032291179484628436766,-72486177156716397799195785,-72486177156716397799195785,-13497032291179484628436766,27365649356220602012115421,56934975329830070113992482,62468656137707794473487360,56934975329830070113992482,27365649356220602012115421,-15213079791673724774215411,-9707009373266303046839900,8049565953404659188744838,8049565953404659188744838,-9707009373266303046839900,-15213079791673724774215411,1146260962253152700157239,-15487752210229205725580044,-32219790862772078980325230,-37617280917962197955556064,-32219790862772078980325230,-15487752210229205725580044,1146260962253152700157239,5197674832406130262526024,15635072688189047065774585,18070072760494822815563491,14915637356776670561874730,14915637356776670561874730,18070072760494822815563491,15635072688189047065774585,5197674832406130262526024,-4612215131576832461830592,-5564484365064759450574426,1313476576180788350521989,9185181374333343956184318,12226482002480483586457340,9185181374333343956184318,1313476576180788350521989,-5564484365064759450574426,-4612215131576832461830592,1537001408203483164197355,-2340661538635854369338283,-9155242706095101236944449,-13352940814874924378918835,-14407549001478611303123573,-14407549001478611303123573,-13352940814874924378918835,-9155242706095101236944449,-2340661538635854369338283,1537001408203483164197355,642052404101380229677198,4295698283714806243498650,6477205090359458677788479,5113283228025453060101372,2579836195512759923850926,1462833225143605633366552,2579836195512759923850926,5113283228025453060101372,6477205090359458677788479,4295698283714806243498650,642052404101380229677198,-1193447172356630122533421,-2462667675431126199921899,-836530574723581623489870,2646665490947996935208661,5568700751281403334732166,7007929278378834868681073,7007929278378834868681073,5568700751281403334732166,2646665490947996935208661,-836530574723581623489870,-2462667675431126199921899,-1193447172356630122533421,870274214732186652157904,168133615775930889562824,-2282018808350277324129712,-4422405792943320861888354,-5214731886690739406429552,-5068387360938846639380700,-4871702287236728165904994,-5068387360938846639380700,-5214731886690739406429552,-4422405792943320861888354,-2282018808350277324129712,168133615775930889562824,870274214732186652157904,-198339300984934276106599,954743406782097747954015,2073631662061378603151185,2026715493964975049967583,909259684789887701662380,-420829816513323894381416,-1190690062961183210807047,-1190690062961183210807047,-420829816513323894381416,909259684789887701662380,2026715493964975049967583,2073631662061378603151185,954743406782097747954015,-198339300984934276106599,-466493490556883975708596,-988673518960053839023172,-692445246621431637026953,508898201737566737374952,2002400175481716995236560,3024663239157292126744734,3478705877342045316093693,3602465939294248744127464,3478705877342045316093693,3024663239157292126744734,2002400175481716995236560,508898201737566737374952,-692445246621431637026953,-988673518960053839023172,-466493490556883975708596,402401342010448078944937,437239255409353126540110,-137776601788171810780171,-1125379820597094434319171,-1758268629122452729283448,-1792179910561074522046164,-1560094641736363354559941,-1354007271894896228386178,-1354007271894896228386178,-1560094641736363354559941,-1792179910561074522046164,-1758268629122452729283448,-1125379820597094434319171,-137776601788171810780171,437239255409353126540110,402401342010448078944937,115369208545918359411913,275290132951832466811994,595678229074322809862135,618985108889570762957526,117145501960049430318582,-553816044783808671529374,-1118115131103080225747508,-1463341061434806172147706,-1569618115403863452229404,-1463341061434806172147706,-1118115131103080225747508,-553816044783808671529374,117145501960049430318582,618985108889570762957526,595678229074322809862135,275290132951832466811994,115369208545918359411913,-59205227034171995665314,-462283451447341945778416,-733215385137331995980639,-354390468059647521171643,424029481118996694833952,1180630873517217857854560,1679619920461500361250142,1895588048488885490338324,1956141587398780410573813,1956141587398780410573813,1895588048488885490338324,1679619920461500361250142,1180630873517217857854560,424029481118996694833952,-354390468059647521171643,-733215385137331995980639,-462283451447341945778416,-59205227034171995665314]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h59 : benchStep sparseNeighbors 171 v58 (-19983894391329415287749385) 0 = v59 := by decide +kernel
private def v60 : Array Int := #[-337469094846419912724298420,95106302031165260865611335,95106302031165260865611335,42808969509602360615513128,108181283930324613889840570,42808969509602360615513128,-46831482697816390083927635,-81656078599039808362802606,-81656078599039808362802606,-46831482697816390083927635,18517853873710557664500405,2193652626170870199875168,-15003271746963336992916930,2193652626170870199875168,18517853873710557664500405,3317148734978245939852716,29429567774780321834732056,47909116266941943793503486,47909116266941943793503486,29429567774780321834732056,3317148734978245939852716,-9868084481307753171494846,-22288473616775084219885226,-21776766430781554161792949,-18509175105181498459411324,-21776766430781554161792949,-22288473616775084219885226,-9868084481307753171494846,6604634153800607853526806,4675248556040928952614273,-6658175077521434771549652,-15439698286648956015801415,-15439698286648956015801415,-6658175077521434771549652,4675248556040928952614273,6604634153800607853526806,-1170469663091000393189330,6038104720468177610709274,14817658936982428771084684,18765178879579229632375142,19386539459262806429870950,18765178879579229632375142,14817658936982428771084684,6038104720468177610709274,-1170469663091000393189330,-2015125982396500357993027,-7022037420458945063864983,-8354121824009838110419704,-5371014333521367249409417,-2306157018883342582183272,-2306157018883342582183272,-5371014333521367249409417,-8354121824009838110419704,-7022037420458945063864983,-2015125982396500357993027,2176584844130533085240685,3016399113873759878912980,-276787816766280990963919,-5235775992868406744283052,-8607743333524238785161245,-9639567055174033021183148,-8607743333524238785161245,-5235775992868406744283052,-276787816766280990963919,3016399113873759878912980,2176584844130533085240685,-782207440821628428523973,793887748161628292585669,4252476588297537470555825,6685520815308673180814241,7064594945235458742031780,6679209802141028955345023,6679209802141028955345023,7064594945235458742031780,6685520815308673180814241,4252476588297537470555825,793887748161628292585669,-782207440821628428523973,-268909450783535761123181,-2039484372562370643321928,-3453123271295744142618531,-2750640600061738667210510,-786997043376203424047263,878675976258263525890230,1497703708957610036986652,878675976258263525890230,-786997043376203424047263,-2750640600061738667210510,-3453123271295744142618531,-2039484372562370643321928,-268909450783535761123181,369850611997346585380151,1232581426003076392715189,684026663288861463702709,-1210234877223048148592989,-3004188587543399990750445,-4061180509301544112116492,-4470437711013787850253000,-4470437711013787850253000,-4061180509301544112116492,-3004188587543399990750445,-1210234877223048148592989,684026663288861463702709,1232581426003076392715189,369850611997346585380151,-347372222525186909644724,-103071977759970825128194,1285443329235723004357638,2526653635167091847725756,2919088079966194364420037,2617261368802888242005112,2101507385345774182737616,1868017084971931753800936,2101507385345774182737616,2617261368802888242005112,2919088079966194364420037,2526653635167091847725756,1285443329235723004357638,-103071977759970825128194,-347372222525186909644724,361405106350219977055421,-319573907268506269892873,-1154595992805333211009525,-1343461664944869246439512,-842931896762644464964615,36768967893304140861023,775725741505480294510871,1134110726166364852897928,1134110726166364852897928,775725741505480294510871,36768967893304140861023,-842931896762644464964615,-1343461664944869246439512,-1154595992805333211009525,-319573907268506269892873,361405106350219977055421,156202796480766604313201,355189198455368433000040,106132042265605028377177,-480693678291544831256316,-1213819030977570519485955,-1691167374847839827653836,-1794223689565666868694719,-1750105524250537360010894,-1722413491861843979920142,-1750105524250537360010894,-1794223689565666868694719,-1691167374847839827653836,-1213819030977570519485955,-480693678291544831256316,106132042265605028377177,355189198455368433000040,156202796480766604313201,-346914242901423586366503,-401761270673753165422046,54294442519165809724070,905477433945558271672974,1562371016307190529959025,1666978858756737814873302,1404287746119214450916002,1054305315322394373928741,818770459048996276535027,818770459048996276535027,1054305315322394373928741,1404287746119214450916002,1666978858756737814873302,1562371016307190529959025,905477433945558271672974,54294442519165809724070,-401761270673753165422046,-346914242901423586366503]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h60 : benchStep sparseNeighbors 171 v59 (-707914593544478651034210066) 0 = v60 := by decide +kernel
private def v61 : Array Int := #[-218673728515932169229887887,-91372539375327677353333387,-91372539375327677353333387,74800024664633676308721664,112518385883455626236643714,74800024664633676308721664,-18135602589556019882913905,9693073022278309265581695,9693073022278309265581695,-18135602589556019882913905,-11891113561886952109467695,-47634295128386712146911224,-63106619411853988738847904,-47634295128386712146911224,-11891113561886952109467695,15790863550408042107852389,27872531454244979216053600,24243123384966746213989507,24243123384966746213989507,27872531454244979216053600,15790863550408042107852389,-7691442171955301473891431,-881060923811245377638402,14443161955595292161587925,21385303099022867231818244,14443161955595292161587925,-881060923811245377638402,-7691442171955301473891431,-325200867889647001360629,-11354335364353057927608960,-21246851961603007041405491,-24232096561291407346309248,-24232096561291407346309248,-21246851961603007041405491,-11354335364353057927608960,-325200867889647001360629,3605575471413340042378070,9550912739264182009751746,9095220921035696064319916,4429153679670134582011878,2038647148093862068780910,4429153679670134582011878,9095220921035696064319916,9550912739264182009751746,3605575471413340042378070,-2999523125545652492900648,-2762001451921682362943726,2950148093835606333272587,9079039647275832181412553,12227236597739054424309010,12227236597739054424309010,9079039647275832181412553,2950148093835606333272587,-2762001451921682362943726,-2999523125545652492900648,1012953438817259384981649,-2091002039032027564439750,-6657538719857219388284693,-8859551547277593213108264,-8808709653070661899682086,-8469381100533104823998988,-8808709653070661899682086,-8859551547277593213108264,-6657538719857219388284693,-2091002039032027564439750,1012953438817259384981649,662078768946254973381245,3170645461622087220245058,4015255989220297551519930,2266870080460366386082861,-387109776060883291442066,-2127125956105910546090708,-2127125956105910546090708,-387109776060883291442066,2266870080460366386082861,4015255989220297551519930,3170645461622087220245058,662078768946254973381245,-1219259775383576093750561,-1793744325447342183262118,-269968850099130232281224,2483453624167814945360838,4812782039895712678658804,5922893192642562347946700,6174896134771009261964506,5922893192642562347946700,4812782039895712678658804,2483453624167814945360838,-269968850099130232281224,-1793744325447342183262118,-1219259775383576093750561,513227774934382896819090,-72145196583946176132805,-1658164130675271689734865,-3078184080478735124730984,-3272703581193451745542105,-2664178611526465314417750,-2185714064781752462954058,-2185714064781752462954058,-2664178611526465314417750,-3272703581193451745542105,-3078184080478735124730984,-1658164130675271689734865,-72145196583946176132805,513227774934382896819090,308609833319089467414505,1066333244637119591905856,1842132088948856421566423,1491929633560216972483268,123328610334191626283842,-1232278922134191120337390,-2136503298868666819154645,-2469639199003297629234912,-2136503298868666819154645,-1232278922134191120337390,123328610334191626283842,1491929633560216972483268,1842132088948856421566423,1066333244637119591905856,308609833319089467414505,-155554134857558142224356,-782313846019297507349805,-855225856763563139982080,120056365565721825366983,1234062612256310759427513,1983752229098411739622850,2345319234392127189796066,2406841921877169744016315,2406841921877169744016315,2345319234392127189796066,1983752229098411739622850,1234062612256310759427513,120056365565721825366983,-855225856763563139982080,-782313846019297507349805,-155554134857558142224356,-32081208769588341733088,-43300790326502015845050,-639902503445291797761630,-1137896196209419146925816,-1128904739782970025481952,-742939044536625446494962,-170185128257983927448093,266275060615724949257706,405551321929647538844122,266275060615724949257706,-170185128257983927448093,-742939044536625446494962,-1128904739782970025481952,-1137896196209419146925816,-639902503445291797761630,-43300790326502015845050,-32081208769588341733088,-245558474192986561108845,218772194553877260670808,965037403992778567628145,1242103822800416536803956,877943583433180735804005,61672356600994633735236,-764106890334374507546512,-1321271008647993501254584,-1599443241740990689467268,-1599443241740990689467268,-1321271008647993501254584,-764106890334374507546512,61672356600994633735236,877943583433180735804005,1242103822800416536803956,965037403992778567628145,218772194553877260670808,-245558474192986561108845]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h61 : benchStep sparseNeighbors 171 v60 (-408886332578262690961110557) 0 = v61 := by decide +kernel
private def v62 : Array Int := #[114782300571055978514402255,-122727857343170544037855896,-122727857343170544037855896,12703316940850238265978117,-13758883376831383558060056,12703316940850238265978117,24967688996638321317924440,68134966440570891042274040,68134966440570891042274040,24967688996638321317924440,-22106502713289710705919140,-31324607701806926035604702,-27396197442283313334680044,-31324607701806926035604702,-22106502713289710705919140,7408914796591480255056072,-5929320723114829150587500,-22796794646410816062309852,-22796794646410816062309852,-5929320723114829150587500,7408914796591480255056072,3230266394354091801244398,17813927462336947042588032,27140948491528932896508210,28908377558541262058536368,27140948491528932896508210,17813927462336947042588032,3230266394354091801244398,-5889289325630837349370575,-11498422264959322820224291,-8499956293154587843636891,-3182682640512258343515782,-3182682640512258343515782,-8499956293154587843636891,-11498422264959322820224291,-5889289325630837349370575,3464187293907200152546743,1209406802120255148057258,-6591933165910309862565687,-13038804208749969648892350,-15151412567764436679976720,-13038804208749969648892350,-6591933165910309862565687,1209406802120255148057258,3464187293907200152546743,-234474580723110500023757,4358572420078228939777312,9446081588519215291147532,11033498091932236291123041,10495986319175116532833277,10495986319175116532833277,11033498091932236291123041,9446081588519215291147532,4358572420078228939777312,-234474580723110500023757,-1257800934009337863714095,-4220208407664910087382430,-4480280874715032869616362,-1557300327416959678640844,1463107865037394731081537,2582801977124963957072432,1463107865037394731081537,-1557300327416959678640844,-4480280874715032869616362,-4220208407664910087382430,-1257800934009337863714095,1170594799608428328214028,1535572982405311929899732,-1097540442738108633316910,-4592708389911870717295451,-6792841843455524246192693,-7694537158356988951302642,-7694537158356988951302642,-6792841843455524246192693,-4592708389911870717295451,-1097540442738108633316910,1535572982405311929899732,1170594799608428328214028,-690582978150650489194588,613186277826418001726848,3139262538408850719397859,4474051597805059513707282,4349224928489943327988478,3623549766191710325718728,3220106343509798677803868,3623549766191710325718728,4349224928489943327988478,4474051597805059513707282,3139262538408850719397859,613186277826418001726848,-690582978150650489194588,83538105988686789436995,-1249475122985831056456175,-1879980730100080322357440,-1102124693905630123430246,444922660258327690817360,1908475365560212878617306,2641754153233389384149841,2641754153233389384149841,1908475365560212878617306,444922660258327690817360,-1102124693905630123430246,-1879980730100080322357440,-1249475122985831056456175,83538105988686789436995,641693038694646839150785,954284797835521962335328,92784059740277383906357,-1416768534048926181821088,-2873422108891438519076848,-3620985417763853323411742,-3799649641176409593131729,-3830750883546499076184776,-3799649641176409593131729,-3620985417763853323411742,-2873422108891438519076848,-1416768534048926181821088,92784059740277383906357,954284797835521962335328,641693038694646839150785,-549086011796298397513438,-319040207436706036492755,468409153477689386802011,1446097542009431841087356,1847223054238946691780029,1557307362053829081226976,1117901862330464565956743,817845040942704973524652,817845040942704973524652,1117901862330464565956743,1557307362053829081226976,1847223054238946691780029,1446097542009431841087356,468409153477689386802011,-319040207436706036492755,-549086011796298397513438,-225641204823169458507443,-426042094545079960769926,-611595462525586705670650,-383929328192505865250718,412899677110163360912959,1216290439580388672309042,1767029580587270423380564,2066813099551976354486558,2147347481503808007613506,2066813099551976354486558,1767029580587270423380564,1216290439580388672309042,412899677110163360912959,-383929328192505865250718,-611595462525586705670650,-426042094545079960769926,-225641204823169458507443,186690985784288918937720,644096930703701648941162,777672723582499983868084,65182287771248358744704,-963024756590978001868576,-1758007091220789243719421,-2172722824841608241462403,-2267460199717624175204167,-2248887867843611702620024,-2248887867843611702620024,-2267460199717624175204167,-2172722824841608241462403,-1758007091220789243719421,-963024756590978001868576,65182287771248358744704,777672723582499983868084,644096930703701648941162,186690985784288918937720]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h62 : benchStep sparseNeighbors 171 v61 (297527379321711333221069029) 0 = v62 := by decide +kernel
private def v63 : Array Int := #[204457388111892504056021964,-9001123208095710815535580,-9001123208095710815535580,-43384085282792715235717472,-83779147923498829459207478,-43384085282792715235717472,27407172966324492566728315,33326283857137827697831795,33326283857137827697831795,27407172966324492566728315,-4877324631691953613211690,14873839912110543106701944,28027128184706297888718972,14873839912110543106701944,-4877324631691953613211690,-6991629579713501012674210,-23864114311050092609681380,-31397594463545689628137520,-31397594463545689628137520,-23864114311050092609681380,-6991629579713501012674210,7835130668338267128049238,11852430401245765138359998,6313550717685717701074375,2322942409211716981365152,6313550717685717701074375,11852430401245765138359998,7835130668338267128049238,-3594561774577775718375892,1272421874115558936316535,10643033673734019263898132,16176470339888942439022835,16176470339888942439022835,10643033673734019263898132,1272421874115558936316535,-3594561774577775718375892,-555784684155463761559762,-6710803453995825648688966,-11348196284292173582425701,-11896500256234239905738762,-11451001060174222919149710,-11896500256234239905738762,-11348196284292173582425701,-6710803453995825648688966,-555784684155463761559762,2344750372311181141227530,5184711821443617134728984,3971962946088417968134718,217138070654487364963465,-2614822523244694816758783,-2614822523244694816758783,217138070654487364963465,3971962946088417968134718,5184711821443617134728984,2344750372311181141227530,-1748515206374280329292427,-1175951429702048996994080,2336896440865595114289209,6076856437406418480247604,8067607059002843904892571,8529114051711044625224344,8067607059002843904892571,6076856437406418480247604,2336896440865595114289209,-1175951429702048996994080,-1748515206374280329292427,200375348071741578717897,-1652506168568659535074700,-4144310553672591511289370,-5104686962030622586071049,-4408663315966770962450194,-3597813049948645505818770,-3597813049948645505818770,-4408663315966770962450194,-5104686962030622586071049,-4144310553672591511289370,-1652506168568659535074700,200375348071741578717897,617844060437702062921696,2025391489186029109503416,2543164991292970366229266,1141036600601512264161090,-934550843552084554627468,-2367818211019168928935842,-2858466477863778482868146,-2367818211019168928935842,-934550843552084554627468,1141036600601512264161090,2543164991292970366229266,2025391489186029109503416,617844060437702062921696,-344080264606312744164650,-826770466859826674146500,76864525035158743323555,1888065423431792900667125,3135219671294293754394230,3638816449233107812130936,3763485103772202596973238,3763485103772202596973238,3638816449233107812130936,3135219671294293754394230,1888065423431792900667125,76864525035158743323555,-826770466859826674146500,-344080264606312744164650,169696684591204317766130,-282090972521236693652782,-1677432893812194370410008,-2469422876908493048090792,-2290425569167306164838711,-1644464499865013895590192,-965759879243580597347976,-680100894000630470914472,-965759879243580597347976,-1644464499865013895590192,-2290425569167306164838711,-2469422876908493048090792,-1677432893812194370410008,-282090972521236693652782,169696684591204317766130,-329030468110308616619339,477663421140893124334110,1178601401430432579914918,1020618082325644776329550,342404377813448254638397,-545962589918221489062212,-1211639975804482083924721,-1480493040393954767735046,-1480493040393954767735046,-1211639975804482083924721,-545962589918221489062212,342404377813448254638397,1020618082325644776329550,1178601401430432579914918,477663421140893124334110,-329030468110308616619339,-144340189853387790404482,-283593232295558965375040,182252534657145866901400,817968441251968240007804,1404649859824494094337712,1653729757927812072118704,1518129738957426257312749,1333775897803012092651274,1271540545302139250782372,1333775897803012092651274,1518129738957426257312749,1653729757927812072118704,1404649859824494094337712,817968441251968240007804,182252534657145866901400,-283593232295558965375040,-144340189853387790404482,418455725880532190433719,312680409998539483528435,-328358338595716658754710,-1180876823726570588921860,-1663854454531883389312476,-1506557464742034210108978,-1042147270770754323233982,-587768012545973166215305,-302187486505451515724127,-302187486505451515724127,-587768012545973166215305,-1042147270770754323233982,-1506557464742034210108978,-1663854454531883389312476,-1180876823726570588921860,-328358338595716658754710,312680409998539483528435,418455725880532190433719]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h63 : benchStep sparseNeighbors 171 v62 (449913102798233592131733756) 0 = v63 := by decide +kernel
private def v64 : Array Int := #[42690600768453519254674815,68293031697505248545561434,68293031697505248545561434,-32046814308132220010182948,-38117849267501196706842514,-32046814308132220010182948,-61286145236298044395423,-23528808286012383434943924,-23528808286012383434943924,-61286145236298044395423,11425268987671442051074669,28621551601880882302248492,33605058611405362352792438,28621551601880882302248492,11425268987671442051074669,-9053877873158013956483834,-10226727643909118307887103,-3724247550881506559958457,-3724247550881506559958457,-10226727643909118307887103,-9053877873158013956483834,2538660921070047343626431,-4791606956890030593017310,-14266831950515338415172783,-17815146811942058976080620,-14266831950515338415172783,-4791606956890030593017310,2538660921070047343626431,1840964404302536654117045,8677033230452276580816809,12370176792409570726609280,12108495824111933560472022,12108495824111933560472022,12370176792409570726609280,8677033230452276580816809,1840964404302536654117045,-2775903034818803091108344,-5069446101377819023181118,-2502747145637582021114878,1622622216566357749550238,3330295120820015433050580,1622622216566357749550238,-2502747145637582021114878,-5069446101377819023181118,-2775903034818803091108344,1704460501211824046882715,211070191411855816408649,-4243396967917881136885405,-7743092621273427951648353,-9148464658284781746566875,-9148464658284781746566875,-7743092621273427951648353,-4243396967917881136885405,211070191411855816408649,1704460501211824046882715,-283331877887785812123353,2321026706004862014589226,4808582259533190488756807,5080254238613950803758720,4201809670611839185407666,3709942971619007164630036,4201809670611839185407666,5080254238613950803758720,4808582259533190488756807,2321026706004862014589226,-283331877887785812123353,-757785825319208691942015,-2299845361198179783125298,-1912046527541253373460264,67264765682078830330871,2139594429858740809687046,3363960055915524650043963,3363960055915524650043963,2139594429858740809687046,67264765682078830330871,-1912046527541253373460264,-2299845361198179783125298,-757785825319208691942015,1054916105791631269910163,958972289409086541971214,-665458683986758028708884,-2617098273236241630697266,-3966095767887648646770829,-4397192134325969096660404,-4404292314391223675562748,-4397192134325969096660404,-3966095767887648646770829,-2617098273236241630697266,-665458683986758028708884,958972289409086541971214,1054916105791631269910163,-321320694352156987111456,416495943719146107521227,1482995666330278283752507,2136437342148135915178638,1798477560682008361902780,986111341386648374865990,530156090878151929037738,530156090878151929037738,986111341386648374865990,1798477560682008361902780,2136437342148135915178638,1482995666330278283752507,416495943719146107521227,-321320694352156987111456,-477538284096964930102661,-1022322118115803766706000,-1302200307498320316322051,-639906054373455860290092,705839505847806476956556,1760248106393811231351546,2385603142941229190939743,2634464368269334463780432,2385603142941229190939743,1760248106393811231351546,705839505847806476956556,-639906054373455860290092,-1302200307498320316322051,-1022322118115803766706000,-477538284096964930102661,219426683583150686320718,635835947751678488935287,538978613042220943510074,-403231690400344249601969,-1226813335916069759205749,-1632266170138115560283774,-1784774372660332399771403,-1732677346337496576488569,-1732677346337496576488569,-1784774372660332399771403,-1632266170138115560283774,-1226813335916069759205749,-403231690400344249601969,538978613042220943510074,635835947751678488935287,219426683583150686320718,118512435473204091967775,170867369237165408985414,681404869205447731205222,941390599979263339249244,664308740044955743673001,170516651164358583883686,-400012193308606897666242,-792418230990296025504078,-897809258192788381615798,-792418230990296025504078,-400012193308606897666242,170516651164358583883686,664308740044955743673001,941390599979263339249244,681404869205447731205222,170867369237165408985414,118512435473204091967775,168340220145151693123953,-337836034864131224100513,-969537111366444203867065,-991991817218485941157982,-464815987392142464685322,352377892449668453909958,1077534019597230953107170,1507570879484232511005914,1715360944053726661494214,1715360944053726661494214,1507570879484232511005914,1077534019597230953107170,352377892449668453909958,-464815987392142464685322,-991991817218485941157982,-969537111366444203867065,-337836034864131224100513,168340220145151693123953]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h64 : benchStep sparseNeighbors 171 v63 (60692847184644940885745975) 0 = v64 := by decide +kernel
private def v65 : Array Int := #[-84930207737640582777357271,40818968890325351083210787,40818968890325351083210787,6585087998755370359379573,25434818206721290200869124,6585087998755370359379573,-15528802004592279091803711,-31528147793595853541323879,-31528147793595853541323879,-15528802004592279091803711,9279659939577451993482132,7489257973037498056682200,2736991529973984614692222,7489257973037498056682200,9279659939577451993482132,-1054404692057659506203313,8210256258107434828690777,16193656256038222395941967,16193656256038222395941967,8210256258107434828690777,-1054404692057659506203313,-3327487195293231314567290,-9961566523650576028491200,-12079056347101210149862188,-11765167354569822829318436,-12079056347101210149862188,-9961566523650576028491200,-3327487195293231314567290,3370345015325701810153778,4386001913876723087039450,846965218087616861534098,-2650388808549519921571283,-2650388808549519921571283,846965218087616861534098,4386001913876723087039450,3370345015325701810153778,-1312951004451602505772709,1207020677792402802233876,5613896548859076945261451,8414663312145728000801776,9165306764787019126910770,8414663312145728000801776,5613896548859076945261451,1207020677792402802233876,-1312951004451602505772709,-527138015289871072233822,-3254676637364626700946119,-5215379178729831887020173,-4989922646048097165850534,-4026887299940990165576708,-4026887299940990165576708,-4989922646048097165850534,-5215379178729831887020173,-3254676637364626700946119,-527138015289871072233822,967856020699297586404628,2228889185529651383339256,1524172406253612954741797,-769238463505459774351368,-2597805583550986270095463,-3165389863514835822230492,-2597805583550986270095463,-769238463505459774351368,1524172406253612954741797,2228889185529651383339256,967856020699297586404628,-569288843885247783367274,-338623919321057349674076,1614471412798951891145456,3533190359340738451274214,4350000828609775726109987,4613822679287919037545559,4613822679287919037545559,4350000828609775726109987,3533190359340738451274214,1614471412798951891145456,-338623919321057349674076,-569288843885247783367274,296361713456866970438970,-768682154663090842592300,-2250584864088174046380469,-2541421310903436941527688,-2022842309952734350570983,-1350566164239806558698840,-1006151975064585035157406,-1350566164239806558698840,-2022842309952734350570983,-2541421310903436941527688,-2250584864088174046380469,-768682154663090842592300,296361713456866970438970,-28448352701991319377271,851040941564715025494377,904340529417834359350052,64849721263637602915601,-994557745347488279115365,-1888803001318417030199426,-2265149505241828813599249,-2265149505241828813599249,-1888803001318417030199426,-994557745347488279115365,64849721263637602915601,904340529417834359350052,851040941564715025494377,-28448352701991319377271,-488380181133131578561451,-509748781434396693569580,373010360202041458185747,1393027180511486350757932,2196177448796314328653349,2458991008059244444609892,2393528187930117022775734,2366163774963769086977824,2393528187930117022775734,2458991008059244444609892,2196177448796314328653349,1393027180511486350757932,373010360202041458185747,-509748781434396693569580,-488380181133131578561451,447677468365083059785815,110817132855216073212767,-469122699078078773240267,-1024241744721405909385573,-1134739017854794865662592,-774995638479032764451606,-411522691439474637651374,-187611696970349728659673,-187611696970349728659673,-411522691439474637651374,-774995638479032764451606,-1134739017854794865662592,-1024241744721405909385573,-469122699078078773240267,110817132855216073212767,447677468365083059785815,220798238101336564329572,347806789782905570461424,325543601425398035654972,24652727281651762943024,-630575870115266096450152,-1164871047270937066465636,-1453837223542921937562485,-1592341346961265083041884,-1619469266548131880996866,-1592341346961265083041884,-1453837223542921937562485,-1164871047270937066465636,-630575870115266096450152,24652727281651762943024,325543601425398035654972,347806789782905570461424,220798238101336564329572,-219323599390927132132738,-511817086510923009789923,-477555613640004025067859,188442370426124401902079,966085415255401595674221,1447543423414402815978535,1630453229789652651133316,1600464539352054691431064,1532704334354874765380252,1532704334354874765380252,1600464539352054691431064,1630453229789652651133316,1447543423414402815978535,966085415255401595674221,188442370426124401902079,-477555613640004025067859,-511817086510923009789923,-219323599390927132132738]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h65 : benchStep sparseNeighbors 171 v64 (-221516271132651079868480139) 0 = v65 := by decide +kernel
private def v66 : Array Int := #[-62220317173021882398360856,-12091332641838571133897787,-12091332641838571133897787,19196837298858508650952321,31751818190969735802532962,19196837298858508650952321,-8174141882225533131779974,-4810794089699989401504471,-4810794089699989401504471,-8174141882225533131779974,-883692465505005712634047,-10636385814491038800320492,-15690467129040266177399424,-10636385814491038800320492,-883692465505005712634047,4200862478741079479114419,9867546605843726761549598,10785938315486106916826542,10785938315486106916826542,9867546605843726761549598,4200862478741079479114419,-3259624286505810637501285,-3017724844380326193368466,873755045463355306785923,2928422200774984649016992,873755045463355306785923,-3017724844380326193368466,-3259624286505810637501285,952584391924292068933327,-2250826258879008923875287,-6276449904419778066821994,-8067677215200188911505263,-8067677215200188911505263,-6276449904419778066821994,-2250826258879008923875287,952584391924292068933327,795551040463606839207713,3587236657515440748715678,4649349297124541698738493,3958969777195105680707794,3474774407310435827307570,3958969777195105680707794,4649349297124541698738493,3587236657515440748715678,795551040463606839207713,-1370882435587280236974944,-2095385928895638324711775,-668748114013090938910897,1419249335277536849019515,2799964683877837703959349,2799964683877837703959349,1419249335277536849019515,-668748114013090938910897,-2095385928895638324711775,-1370882435587280236974944,793838407033475178064084,-13938732223692690562136,-1862743321930576636558734,-3395743814124788190840172,-3987614765111688164353556,-4021740408408114796253224,-3987614765111688164353556,-3395743814124788190840172,-1862743321930576636558734,-13938732223692690562136,793838407033475178064084,156911660172016364577222,1222660756391388188549297,2155621856811334451773034,2155142563300709505547201,1406560517379670535103119,843909921527481077473345,843909921527481077473345,1406560517379670535103119,2155142563300709505547201,2155621856811334451773034,1222660756391388188549297,156911660172016364577222,-515378409685614919842468,-1106754442855062824138420,-1065065721407161280382955,-55473425985068730731546,1107842966141365367842882,1780876716320129534128482,1996214019612567330494940,1780876716320129534128482,1107842966141365367842882,-55473425985068730731546,-1065065721407161280382955,-1106754442855062824138420,-515378409685614919842468,149273692454053723802316,266833314277263932435618,-337338815209384451619112,-1293018761613464228262189,-1733048444055391946119255,-1780596528792496534598811,-1750978682970751327901363,-1750978682970751327901363,-1780596528792496534598811,-1733048444055391946119255,-1293018761613464228262189,-337338815209384451619112,266833314277263932435618,149273692454053723802316,20297467083911120051731,348917201708770885713902,1145295426260154359406941,1379397297103626974056584,1012575508153052489053862,519826560142018640011312,72067888052943321477994,-118466028564123038966376,72067888052943321477994,519826560142018640011312,1012575508153052489053862,1379397297103626974056584,1145295426260154359406941,348917201708770885713902,20297467083911120051731,191041979606326629442312,-346223802072220379469087,-699966704391495272958643,-443747319052960163466308,-5479671278841157341686,490198476747430265921154,843733290035791953669978,948746960974664779403761,948746960974664779403761,843733290035791953669978,490198476747430265921154,-5479671278841157341686,-443747319052960163466308,-699966704391495272958643,-346223802072220379469087,191041979606326629442312,64343572246138488324578,115463740596106698125344,-274959292372184989788832,-643868926807826745844720,-885570243895681666918021,-916151096787960197014984,-712812955009002209046120,-539272004793948728059082,-494497419153480092642610,-539272004793948728059082,-712812955009002209046120,-916151096787960197014984,-885570243895681666918021,-643868926807826745844720,-274959292372184989788832,115463740596106698125344,64343572246138488324578,-291018848409586445460351,-128274185146689022409601,349975675123504998228552,838726130322447369204358,1030062651006912884373486,801091727658851083891749,429299691952598503381478,116978993640340395909199,-78641739802467507227434,-78641739802467507227434,116978993640340395909199,429299691952598503381478,801091727658851083891749,1030062651006912884373486,838726130322447369204358,349975675123504998228552,-128274185146689022409601,-291018848409586445460351]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h66 : benchStep sparseNeighbors 171 v65 (-143858254953672584564782430) 0 = v66 := by decide +kernel
private def v67 : Array Int := #[5768544004516476948147364,-23362994325032209078773360,-23362994325032209078773360,6675549577205642135350730,4589421134639896231100126,6675549577205642135350730,2865964929162474736493311,11636866574371416942480922,11636866574371416942480922,2865964929162474736493311,-4742118612131765691436449,-8905610645140960744941776,-9322483177409842569996842,-8905610645140960744941776,-4742118612131765691436449,2706505009452584218045800,1322752715314170996403879,-1871190775963131343540861,-1871190775963131343540861,1322752715314170996403879,2706505009452584218045800,-115104232593963569196007,3155263680243563919251374,6220055158104525155697409,7184032291498546624214404,6220055158104525155697409,3155263680243563919251374,-115104232593963569196007,-1127662847405771973453181,-3364628688741640381304247,-3854154198676521342516806,-3108205688876085514508978,-3108205688876085514508978,-3854154198676521342516806,-3364628688741640381304247,-1127662847405771973453181,1073552684956814255962286,1382524427724702419381574,-230568507323794651165191,-2000789396029614899302330,-2617485508254491053676240,-2000789396029614899302330,-230568507323794651165191,1382524427724702419381574,1073552684956814255962286,-519935213622248998002114,466475094224407084916680,2301962224966516144363005,3356177064947917789301011,3643603030141113100387448,3643603030141113100387448,3356177064947917789301011,2301962224966516144363005,466475094224407084916680,-519935213622248998002114,-5248751247568374410561,-1156890666177297379859038,-1863052169145166187704745,-1538153785097438850153352,-947799764470376821538068,-687480319412738765841724,-947799764470376821538068,-1538153785097438850153352,-1863052169145166187704745,-1156890666177297379859038,-5248751247568374410561,394366310884185622632493,920613027530909199330829,380582118145598355861127,-643935221708063203411417,-1495586411946790870201818,-1981793998679954483406894,-1981793998679954483406894,-1495586411946790870201818,-643935221708063203411417,380582118145598355861127,920613027530909199330829,394366310884185622632493,-533735775951728803323264,-271377215461492166282398,585697167539742405571064,1327474459177391870398718,1773461398167552363329190,1822952212897836448414112,1747615909753718567400928,1822952212897836448414112,1773461398167552363329190,1327474459177391870398718,585697167539742405571064,-271377215461492166282398,-533735775951728803323264,120669573384331018358783,-315985347327083226676841,-673312888234643066884421,-798953601400326945742422,-488843681954592996684490,-3412996369686410559948,199117383658269284634866,199117383658269284634866,-3412996369686410559948,-488843681954592996684490,-798953601400326945742422,-673312888234643066884421,-315985347327083226676841,120669573384331018358783,343009071696930859489443,535509393611667483268876,514094974435821904162041,78286367258556847771508,-642124542954621451734080,-1095069809858670450595078,-1337734429174895528381499,-1460327667886286454039216,-1337734429174895528381499,-1095069809858670450595078,-642124542954621451734080,78286367258556847771508,514094974435821904162041,535509393611667483268876,343009071696930859489443,-146119022146064072967434,-299205607768564929414186,-214586712336267033448104,289807176989936490400455,636702622267507701632287,741691635255059519332362,778754926114106069709019,712312686551848194883665,712312686551848194883665,778754926114106069709019,741691635255059519332362,636702622267507701632287,289807176989936490400455,-214586712336267033448104,-299205607768564929414186,-146119022146064072967434,-112787313353842140302296,-144096052615124275672078,-385893887229483332714196,-435454778382961839553960,-178092635261824295402463,116727026175354819888554,424787350794252193807743,623507130685847320066774,661666432756497088234490,623507130685847320066774,424787350794252193807743,116727026175354819888554,-178092635261824295402463,-435454778382961839553960,-385893887229483332714196,-144096052615124275672078,-112787313353842140302296,-63930612900550534085023,238764139556163739218123,550956393399680055131269,461210106950406146968486,110378687277790040333366,-342358997724130476178041,-710893330497770926260156,-901427007652819940951158,-995432170109555932019927,-995432170109555932019927,-901427007652819940951158,-710893330497770926260156,-342358997724130476178041,110378687277790040333366,461210106950406146968486,550956393399680055131269,238764139556163739218123,-63930612900550534085023]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h67 : benchStep sparseNeighbors 171 v66 (29951209288193619215942938) 0 = v67 := by decide +kernel
private def v68 : Array Int := #[25675259068131602541291647,-6329479608670193764175140,-6329479608670193764175140,-4270741686858421168699001,-10101156346910300001883416,-4270741686858421168699001,4664686894304332641453427,7539708392828626730486471,7539708392828626730486471,4664686894304332641453427,-2010387991211730793998786,-110208346656676929596040,1720130306534649707996570,-110208346656676929596040,-2010387991211730793998786,-379206449167994344977203,-3437096185435184486924503,-5372444433596691882163787,-5372444433596691882163787,-3437096185435184486924503,-379206449167994344977203,1369477153548735782539746,2915425762859155077130028,2828498023540543339303012,2481317386530616595295140,2828498023540543339303012,2915425762859155077130028,1369477153548735782539746,-1023655808654087275156394,-789701678031785197698237,671126557376953628668037,1823452657766358969907459,1823452657766358969907459,671126557376953628668037,-789701678031785197698237,-1023655808654087275156394,201401460921088532842959,-880870039323469520680648,-2178908565808640270077793,-2810633808041861672178756,-2930784109529174626847720,-2810633808041861672178756,-2178908565808640270077793,-880870039323469520680648,201401460921088532842959,377888361756355586609367,1218161288703320254140968,1573402125330627604575977,1228253802186404022591512,746225106921809349330097,746225106921809349330097,1228253802186404022591512,1573402125330627604575977,1218161288703320254140968,377888361756355586609367,-361846541384451555897830,-620565894114068920008784,-189960235646277848282995,707765722644036850807968,1296765579952107920084671,1428018533981563590884972,1296765579952107920084671,707765722644036850807968,-189960235646277848282995,-620565894114068920008784,-361846541384451555897830,110251284870119855314606,-72871036316831536487313,-830093402782483295674589,-1415274390698853318470880,-1515269158890444546766429,-1542092371858305925173464,-1542092371858305925173464,-1515269158890444546766429,-1415274390698853318470880,-830093402782483295674589,-72871036316831536487313,110251284870119855314606,-72326678520058751967963,377642494441382130649860,885025899757437246681433,808008178789909978923052,518648360096094837955157,239401284583108451196324,80551195752302499284168,239401284583108451196324,518648360096094837955157,808008178789909978923052,885025899757437246681433,377642494441382130649860,-72326678520058751967963,28797342029786312758214,-308151938216043630700383,-208237654954781181197048,187176880831833608438299,561374906761638975096380,873883073735499120717101,968210412878955907469243,968210412878955907469243,873883073735499120717101,561374906761638975096380,187176880831833608438299,-208237654954781181197048,-308151938216043630700383,28797342029786312758214,210854337081369499246039,147995952085168592471136,-300282010037832505568527,-673786258896325368166140,-926186468432466324285833,-951669089084630798318636,-868625477790419765966692,-852608717929556097725936,-868625477790419765966692,-951669089084630798318636,-926186468432466324285833,-673786258896325368166140,-300282010037832505568527,147995952085168592471136,210854337081369499246039,-213079902040600485899117,-12177209018340372043493,218857271656415776149030,400949837980833285161309,406295027462461930256336,219777572537928882708445,69494564253441249113967,-21820920952883309526767,-21820920952883309526767,69494564253441249113967,219777572537928882708445,406295027462461930256336,400949837980833285161309,218857271656415776149030,-12177209018340372043493,-213079902040600485899117,-115381548105575143506412,-154285297542110681048720,-81176650752831875988573,82822736390558016137544,375801736603496736522661,571836644833093716931732,648360380079776861785395,680662218454327673663832,680775294256279165861024,680662218454327673663832,648360380079776861785395,571836644833093716931732,375801736603496736522661,82822736390558016137544,-81176650752831875988573,-154285297542110681048720,-115381548105575143506412,125976826202321598915827,230142414530163105071872,169984306661962277800335,-160013584934975076803521,-494696304418510464165978,-661880252306450361440699,-702271628407343403432902,-658031019127227344405566,-611685614320031464669821,-611685614320031464669821,-658031019127227344405566,-702271628407343403432902,-661880252306450361440699,-494696304418510464165978,-160013584934975076803521,169984306661962277800335,230142414530163105071872,125976826202321598915827]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h68 : benchStep sparseNeighbors 171 v67 (72401247718196020698838367) 0 = v68 := by decide +kernel
private def v69 : Array Int := #[9336328615044827193863740,4973881425692687606534090,4973881425692687606534090,-4226240668447534394118658,-6121025805399976404775340,-4226240668447534394118658,1148370368101797838192644,-557580786757789020241989,-557580786757789020241989,1148370368101797838192644,738175913044476879955681,3104596983424001916849392,4114111225150515837453288,3104596983424001916849392,738175913044476879955681,-1162581260239024421253515,-2128323434233395534302776,-1889803249082743656089608,-1889803249082743656089608,-2128323434233395534302776,-1162581260239024421253515,722861827005288259298194,263097421831268720910852,-918218254498792098087626,-1440987504579579145906632,-918218254498792098087626,263097421831268720910852,722861827005288259298194,-99693102885430402996180,872595059998647422422976,1788132392283770246385713,2062976707643436234147172,2062976707643436234147172,1788132392283770246385713,872595059998647422422976,-99693102885430402996180,-308476197517880955086707,-999301177539476351372520,-1008423040503131134722115,-640634551086288926428408,-481912086707386705882400,-640634551086288926428408,-1008423040503131134722115,-999301177539476351372520,-308476197517880955086707,437150314125888311077313,461295778924255435055876,-95558027244626511500988,-665383839001920217457836,-1042154894529151416135224,-1042154894529151416135224,-665383839001920217457836,-95558027244626511500988,461295778924255435055876,437150314125888311077313,-205297283804425014572124,141278434329631604407608,633395449082579175370660,977917722233563833731856,1052901634985063341674656,1001796630031222688482608,1052901634985063341674656,977917722233563833731856,633395449082579175370660,141278434329631604407608,-205297283804425014572124,-129401761779959713703246,-439586159212064538935304,-605637478228684397645487,-500900535789164023037836,-194785815281811183600224,-12624936479668010489758,-12624936479668010489758,-194785815281811183600224,-500900535789164023037836,-605637478228684397645487,-439586159212064538935304,-129401761779959713703246,208539183125244668022297,333689876619842001643332,261625460009029704652261,-93141746034331945974200,-447876105719141339304452,-616068488285898106514224,-668961348792483133015794,-616068488285898106514224,-447876105719141339304452,-93141746034331945974200,261625460009029704652261,333689876619842001643332,208539183125244668022297,-21628327569564290951171,-26410554956335402854328,167625067880451481334542,446198603025413327051844,509860935936240423429140,467340397444747607431776,440811771229890114974208,440811771229890114974208,467340397444747607431776,509860935936240423429140,446198603025413327051844,167625067880451481334542,-26410554956335402854328,-21628327569564290951171,-48463816943985952713260,-162102206504644920159120,-422372790344732526282096,-440284387149951187195464,-250830960387092769985316,-70281828934377862616632,85489322900826071728972,155528028271305663951568,85489322900826071728972,-70281828934377862616632,-250830960387092769985316,-440284387149951187195464,-422372790344732526282096,-162102206504644920159120,-48463816943985952713260,-70989717584656697352586,129165710487410824929795,238132656647555140169396,109708503178774585330904,-31606935373439071127826,-181868940888323364517039,-293315316755900455654423,-312123039708811084580572,-312123039708811084580572,-293315316755900455654423,-181868940888323364517039,-31606935373439071127826,109708503178774585330904,238132656647555140169396,129165710487410824929795,-70989717584656697352586,-11245958850226462960138,-21688588725222494565388,145188223213509940191175,259722306134428380874928,305327689941986122880244,286082835969870646399236,181468352544220774579508,107092684189355158158232,94311366362825798934488,107092684189355158158232,181468352544220774579508,286082835969870646399236,305327689941986122880244,259722306134428380874928,145188223213509940191175,-21688588725222494565388,-11245958850226462960138,114760866424587961565460,26294287216598052161030,-165333118699754528768942,-323065912118822046216672,-363269364247370685584015,-249329551389263414144487,-99714246520807127129138,15065355806729667346504,91720879263348030449469,91720879263348030449469,15065355806729667346504,-99714246520807127129138,-249329551389263414144487,-363269364247370685584015,-323065912118822046216672,-165333118699754528768942,26294287216598052161030,114760866424587961565460]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h69 : benchStep sparseNeighbors 171 v68 (21995287832385214722214020) 0 = v69 := by decide +kernel
private def v70 : Array Int := #[-3443615430408997205242528,3962943566890004001503832,3962943566890004001503832,-556354798363279980290595,380119940974728384346886,-556354798363279980290595,-941048558736844617555574,-2537768683928984226640663,-2537768683928984226640663,-941048558736844617555574,962062657053379799485745,1424950036222862344967240,1314425895166938481035590,1424950036222862344967240,962062657053379799485745,-404188272352361674138049,135267554479187342285176,841375766180007319916038,841375766180007319916038,135267554479187342285176,-404188272352361674138049,-126581881294538680915867,-825533669683506125537034,-1344907666137243134855279,-1490089591876199040060124,-1344907666137243134855279,-825533669683506125537034,-126581881294538680915867,287679511946578375261943,666674320192289337503944,631393343385140218242851,369356703055159604227819,369356703055159604227819,631393343385140218242851,666674320192289337503944,287679511946578375261943,-200548187374763008235511,-178259529228166146827138,259849857410105662048937,653235239185617006335310,760374524055991783167080,653235239185617006335310,259849857410105662048937,-178259529228166146827138,-200548187374763008235511,88800731931581069804653,-191511204763884727104634,-600499106804129259394079,-755951156144570813380223,-775387106308461235746604,-775387106308461235746604,-755951156144570813380223,-600499106804129259394079,-191511204763884727104634,88800731931581069804653,9440827463495662846371,281320620887548970350934,378395894224975941011029,229668866750120581448432,64764866972235694531422,-3756392047512169900652,64764866972235694531422,229668866750120581448432,378395894224975941011029,281320620887548970350934,9440827463495662846371,-102654383271402883841799,-203742752854565815217656,2670902385679976483189,269872026052174142578153,453349290944755696060242,562257676176425596537264,562257676176425596537264,453349290944755696060242,269872026052174142578153,2670902385679976483189,-203742752854565815217656,-102654383271402883841799,156249232313982594134587,42391235066366198516222,-190851835949374072525273,-336729120766306304854530,-427695252010217228265568,-416096037598465944004244,-375763307071352004059548,-416096037598465944004244,-427695252010217228265568,-336729120766306304854530,-190851835949374072525273,42391235066366198516222,156249232313982594134587,-28437395279721607704411,103750803206596413607784,152446207203265917015549,154854370254345706260963,51408359395217016603020,-98064392872460698302988,-135860317231611781443494,-135860317231611781443494,-98064392872460698302988,51408359395217016603020,154854370254345706260963,152446207203265917015549,103750803206596413607784,-28437395279721607704411,-125554541171455083533082,-151577122679652207701664,-113330920904150303374070,18721487979375026322052,232017446615562265024023,336675438250497512433110,387960011546853983505925,428356108843810204245216,387960011546853983505925,336675438250497512433110,232017446615562265024023,18721487979375026322052,-113330920904150303374070,-151577122679652207701664,-125554541171455083533082,47767345967975914691009,80076550102555015570217,59309746164746284885586,-91081460144153140680818,-171865259334735967087435,-178483852936718738405453,-190223449897110307247531,-163016954740398847461735,-163016954740398847461735,-190223449897110307247531,-178483852936718738405453,-171865259334735967087435,-91081460144153140680818,59309746164746284885586,80076550102555015570217,47767345967975914691009,48376847331306821808516,53079425782881128200334,116933053725595276423117,112021796615633056771032,11307794273000441748740,-75723631685626079458738,-166657628199075475396628,-222872402487587268925026,-226618952512215791945742,-222872402487587268925026,-166657628199075475396628,-75723631685626079458738,11307794273000441748740,112021796615633056771032,116933053725595276423117,53079425782881128200334,48376847331306821808516,15048328366371589200892,-83506799850615524729008,-173271990413936548429855,-123691953599186893286854,-7345467431670956605987,128426915143678956566327,233286992931557674180761,280567669476116836058071,308190285622258654888693,308190285622258654888693,280567669476116836058071,233286992931557674180761,128426915143678956566327,-7345467431670956605987,-123691953599186893286854,-173271990413936548429855,-83506799850615524729008,15048328366371589200892]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h70 : benchStep sparseNeighbors 171 v69 (-13391378281794372418310708) 0 = v70 := by decide +kernel
private def v71 : Array Int := #[-3672797249077358560096152,343093279092455200317595,343093279092455200317595,864246265198903541654481,1737640169195479589145148,864246265198903541654481,-707110789016022062478273,-915676168664579614137116,-915676168664579614137116,-707110789016022062478273,214980759612843395558793,-225685369786315901473688,-542885763052229123514770,-225685369786315901473688,214980759612843395558793,145214660554522335318020,653758851283138529838661,881021994035553313288641,881021994035553313288641,653758851283138529838661,145214660554522335318020,-275368109897000086909196,-442342601727526591877224,-338229894460210680925274,-268350393804152421422844,-338229894460210680925274,-442342601727526591877224,-275368109897000086909196,161284722294821501525428,48547632535613302273692,-221325215977577650276303,-420637448331533562942343,-420637448331533562942343,-221325215977577650276303,48547632535613302273692,161284722294821501525428,6709509886108571134824,221645190606196380080600,416593110586180342480665,489636165453365218559860,494409671864630749633050,489636165453365218559860,416593110586180342480665,221645190606196380080600,6709509886108571134824,-101297943787603102142840,-230789576362952433290112,-257807271751419502803597,-168367382794511550776582,-56720024286699734993667,-56720024286699734993667,-168367382794511550776582,-257807271751419502803597,-230789576362952433290112,-101297943787603102142840,63724216693161341096132,84054398387282107822952,-8477895492490315638005,-190068184754558598593456,-289818820629242344981541,-296729126319599889355836,-289818820629242344981541,-190068184754558598593456,-8477895492490315638005,84054398387282107822952,63724216693161341096132,4338541989278640279524,42317366582313851829644,198264831594452861342657,299660581529008661882794,282772146342272842825459,284756097376086869164484,284756097376086869164484,282772146342272842825459,299660581529008661882794,198264831594452861342657,42317366582313851829644,4338541989278640279524,15050259721838120577796,-84802729351497846826808,-188109158711214321796263,-139741429872174458865516,-76259874845086091920347,-21776302064460419474092,20602642692695742179052,-21776302064460419474092,-76259874845086091920347,-139741429872174458865516,-188109158711214321796263,-84802729351497846826808,15050259721838120577796,-17131628330528283492375,57741235720090590886213,15535139653158968807678,-72987455522260152415159,-138941510528578747704990,-203607797647726441171251,-209467934383226240059133,-209467934383226240059133,-203607797647726441171251,-138941510528578747704990,-72987455522260152415159,15535139653158968807678,57741235720090590886213,-17131628330528283492375,-52170621888842885144849,-24185757881429280547976,91569661730178293448489,163040383690134477158212,211310543607980556126257,204614121851343521176996,177866432352726082222578,178165479149686709201392,177866432352726082222578,204614121851343521176996,211310543607980556126257,163040383690134477158212,91569661730178293448489,-24185757881429280547976,-52170621888842885144849,55978282045287882045985,-42092209908687034700,-46958103284172302992186,-83835355206131460734095,-83242215898560225450194,-35777084250488051733199,-6395388566428834249807,13584360753351972171107,13584360753351972171107,-6395388566428834249807,-35777084250488051733199,-83242215898560225450194,-83835355206131460734095,-46958103284172302992186,-42092209908687034700,55978282045287882045985,32388300266613107363227,36375006862880955333996,7523574652692043710460,-34568287011668987516216,-105567106836874130495619,-143985038122293108393688,-153448674599367883797916,-157759030250424931104872,-155398143211454922996136,-157759030250424931104872,-153448674599367883797916,-143985038122293108393688,-105567106836874130495619,-34568287011668987516216,7523574652692043710460,36375006862880955333996,32388300266613107363227,-35129952519308702920492,-56767388933377009220113,-37186273941326013392411,48337392495620828158307,128064552433125561799245,161525688087261079864776,166613324735094237769032,151947247867153584747800,139266600098572430075996,139266600098572430075996,151947247867153584747800,166613324735094237769032,161525688087261079864776,128064552433125561799245,48337392495620828158307,-37186273941326013392411,-56767388933377009220113,-35129952519308702920492]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h71 : benchStep sparseNeighbors 171 v70 (-11598684382857366563103816) 0 = v71 := by decide +kernel
private def v72 : Array Int := #[-636975850758691856239558,-727817535590520228978928,-727817535590520228978928,457946490607333112847354,583326751253558255669920,457946490607333112847354,-62134513639148578397530,210528343875236429195782,210528343875236429195782,-62134513639148578397530,-133822646964677098795280,-415911115801295561444064,-520679088830684404644326,-415911115801295561444064,-133822646964677098795280,151028899271455246611034,234959548228865869889268,159629424215783715790726,159629424215783715790726,234959548228865869889268,151028899271455246611034,-87295586342569452760084,12597924038485749319600,182125185477901616608588,244309302487618138842048,182125185477901616608588,12597924038485749319600,-87295586342569452760084,1534223130918166579920,-139512904114906104976030,-246433035944111972430624,-264497115255478347373854,-264497115255478347373854,-246433035944111972430624,-139512904114906104976030,1534223130918166579920,50842392750462346173076,144538127188351781320900,112329118071666197057670,43952711060488593124820,24557385670263841247700,43952711060488593124820,112329118071666197057670,144538127188351781320900,50842392750462346173076,-76301451396400413236204,-55174012151925861546066,40535261787863824263110,111814974617625379668264,172410483287942448085284,172410483287942448085284,111814974617625379668264,40535261787863824263110,-55174012151925861546066,-76301451396400413236204,29412363171271497789280,-36259000773117796802524,-96685221358186903638762,-142038642796382209491472,-144356474437010061729598,-123565495079710421621448,-144356474437010061729598,-142038642796382209491472,-96685221358186903638762,-36259000773117796802524,29412363171271497789280,36289113645815466676764,77470100601462781918194,89703862422725525235606,66489592972416239150792,6493496611748076077842,-20193362602247199642474,-20193362602247199642474,6493496611748076077842,66489592972416239150792,89703862422725525235606,77470100601462781918194,36289113645815466676764,-39854579972656899153446,-53126615044534149415408,-41414276916006776127504,21627413516322209388692,78365687758341437492404,98795279535016681018264,107023721856800419262518,98795279535016681018264,78365687758341437492404,21627413516322209388692,-41414276916006776127504,-53126615044534149415408,-39854579972656899153446,-3564884328343454228816,-3965054458280028033196,-33548062444568959545316,-76906032160693526274622,-76671892427923067069020,-63965067617281895758988,-58217479900304567101454,-58217479900304567101454,-63965067617281895758988,-76671892427923067069020,-76906032160693526274622,-33548062444568959545316,-3965054458280028033196,-3564884328343454228816,14618803623421630970934,33008451736816725670592,81337542691650992577846,78350318364365979782976,36706239341590821031666,4455194967484563489588,-23107158842999312930696,-36034282554296371330896,-23107158842999312930696,4455194967484563489588,36706239341590821031666,78350318364365979782976,81337542691650992577846,33008451736816725670592,14618803623421630970934,16550593030742490517674,-23437619493583587594570,-43538255926268078674038,-15725667610962875847514,5186342882328281927868,28853348272674025411648,49080125857140708934694,50063710227456075244262,50063710227456075244262,49080125857140708934694,28853348272674025411648,5186342882328281927868,-15725667610962875847514,-43538255926268078674038,-23437619493583587594570,16550593030742490517674,455947455483125239376,1894401879981323472448,-34042357088574207443210,-52435045745739460553888,-56040655718267140430172,-49896068762934973843120,-25355968587387102964734,-10443997658173654048956,-9816138797001057715538,-10443997658173654048956,-25355968587387102964734,-49896068762934973843120,-56040655718267140430172,-52435045745739460553888,-34042357088574207443210,1894401879981323472448,455947455483125239376,-24379088666763901856886,-3552919331140653615680,35468585077816817982650,63833566132822604601078,69727686734338790011248,45125732209052560678970,16039223232753672420972,-5327780016126147057760,-21943325496153839277212,-21943325496153839277212,-5327780016126147057760,16039223232753672420972,45125732209052560678970,69727686734338790011248,63833566132822604601078,35468585077816817982650,-3552919331140653615680,-24379088666763901856886]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h72 : benchStep sparseNeighbors 171 v71 (-1323162408943602256874748) 0 = v72 := by decide +kernel
private def v73 : Array Int := #[441704598313387180759632,-323520144488320716701212,-323520144488320716701212,3903045899125877489244,-118685402215901373871584,3903045899125877489244,118741071716596881803792,253076867464999253227136,253076867464999253227136,118741071716596881803792,-92057181940123023341292,-111518933114624066961360,-91506695420550832915112,-111518933114624066961360,-92057181940123023341292,26439238960105067653504,-44352329762346331909396,-115566744221810624957760,-115566744221810624957760,-44352329762346331909396,26439238960105067653504,25648142325953057534524,94872106576635202942152,140566047771163154037164,154514988876413970050920,140566047771163154037164,94872106576635202942152,25648142325953057534524,-31427970518661430242138,-62729229857259530912618,-53005080721842296239206,-15985566503318129981322,-15985566503318129981322,-53005080721842296239206,-62729229857259530912618,-31427970518661430242138,14596886770943673118550,10554079474078567551680,-45104865404688499029560,-89818189552092453745560,-96267841814094612327500,-89818189552092453745560,-45104865404688499029560,10554079474078567551680,14596886770943673118550,-11178257003309814386234,26670108198972838079596,74784343571148383370534,82832456974568791309814,84813585119599778775022,84813585119599778775022,82832456974568791309814,74784343571148383370534,26670108198972838079596,-11178257003309814386234,1198762077760038556230,-31574358711053373477952,-36742938538420279190554,-15708369805543446208352,4921454038976073075996,15721292497370373426424,4921454038976073075996,-15708369805543446208352,-36742938538420279190554,-31574358711053373477952,1198762077760038556230,13901268755543231138620,24605446506153767356214,-8771391957110246111112,-42533403845431864935690,-62937919569865113202084,-75802834115402506634896,-75802834115402506634896,-62937919569865113202084,-42533403845431864935690,-8771391957110246111112,24605446506153767356214,13901268755543231138620,-24367440185342165000656,-5022759544234414264504,25220666890713881307146,39566941648859832407656,52768822590298242807582,49506996107056270329848,40768874064929828548672,49506996107056270329848,52768822590298242807582,39566941648859832407656,25220666890713881307146,-5022759544234414264504,-24367440185342165000656,3807620929301429454884,-15748147361635744094548,-15724117523497507489908,-14950260566219792538506,283435805763609368740,23619631089615734899086,24495012476934953158748,24495012476934953158748,23619631089615734899086,283435805763609368740,-14950260566219792538506,-15724117523497507489908,-15748147361635744094548,3807620929301429454884,22556540945632174364880,21450532108597475018160,14581729661102763353504,-2949637300655266130072,-36732720101763742731562,-49104405416798720380696,-54617799019801486522794,-62521857031695609575776,-54617799019801486522794,-49104405416798720380696,-36732720101763742731562,-2949637300655266130072,14581729661102763353504,21450532108597475018160,22556540945632174364880,-6468466534697507911812,-11508362743880115485600,-11294695510392413190744,12860246548070574630592,22247513886465836105484,20175865698222298575962,24465128379054594201112,19742258232126388152870,19742258232126388152870,24465128379054594201112,20175865698222298575962,22247513886465836105484,12860246548070574630592,-11294695510392413190744,-11508362743880115485600,-6468466534697507911812,-9487013087180741482444,-8557770349256014913760,-18214368074970380766320,-15785683476910907782608,1982979706082322373564,13808022291154297044552,28304850925333631817478,36700623187928637163712,35352774146257163836188,36700623187928637163712,28304850925333631817478,13808022291154297044552,1982979706082322373564,-15785683476910907782608,-18214368074970380766320,-8557770349256014913760,-9487013087180741482444,-3096971875657528376304,13439845746517364837588,28132691593089067014636,18718868977841939996800,483596877868564295988,-20169814514109651841072,-35454085157395663186644,-41704068508960923869930,-47531241967454698099466,-47531241967454698099466,-41704068508960923869930,-35454085157395663186644,-20169814514109651841072,483596877868564295988,18718868977841939996800,28132691593089067014636,13439845746517364837588,-3096971875657528376304]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h73 : benchStep sparseNeighbors 171 v72 (1897339669494427638717488) 0 = v73 := by decide +kernel
private def v74 : Array Int := #[241508270251558898698616,3402097508290967676080,3402097508290967676080,-70387607522625955541868,-133080462248391171969664,-70387607522625955541868,53403798309378040413728,54009954329645738772116,54009954329645738772116,53403798309378040413728,-10690952200268449413460,28334987836765321907368,51982380257129122616032,28334987836765321907368,-10690952200268449413460,-15889262799881094774012,-57265465968654290627592,-67863665871754732655544,-67863665871754732655544,-57265465968654290627592,-15889262799881094774012,27154145160819309440900,32566788715773120163972,20477374243731789905388,18027474092068798196164,20477374243731789905388,32566788715773120163972,27154145160819309440900,-11930121286284232707864,1536411731474602517452,21800303030439743310256,40004358056229631794496,40004358056229631794496,21800303030439743310256,1536411731474602517452,-11930121286284232707864,-5382039848919838997096,-23210727239544565615636,-37381620111398538665356,-42717312349774967492752,-41980341871621609903720,-42717312349774967492752,-37381620111398538665356,-23210727239544565615636,-5382039848919838997096,10891398336623176276424,20439755563387156986024,22500470898967972512624,13887957967399836238080,2202757264327950514196,2202757264327950514196,13887957967399836238080,22500470898967972512624,20439755563387156986024,10891398336623176276424,-4245900452666189369352,-4218270715953695695860,2866927450982290717024,20323992630975990428016,28918211100727877465928,27864410086346690432244,28918211100727877465928,20323992630975990428016,2866927450982290717024,-4218270715953695695860,-4245900452666189369352,-3585991145662773352716,-5047812488380882851572,-21457646049178036533180,-31824855631781009496864,-26847335030047231565512,-27822136976935074456040,-27822136976935074456040,-26847335030047231565512,-31824855631781009496864,-21457646049178036533180,-5047812488380882851572,-3585991145662773352716,-3062017221025497765548,7887677081935463216868,19703858563951639359840,12017868918013829898160,7505681235998468867556,2911586536511139577108,-3601651062822566292600,2911586536511139577108,7505681235998468867556,12017868918013829898160,19703858563951639359840,7887677081935463216868,-3062017221025497765548,3891485507251740287836,-5274434554072418928520,1131591779071427633020,9664569419420806732000,15168009243991554463560,23332062543452868761428,21250857687039690837784,21250857687039690837784,23332062543452868761428,15168009243991554463560,9664569419420806732000,1131591779071427633020,-5274434554072418928520,3891485507251740287836,7281323759321281075632,2394685920128094402376,-11405819039512881256520,-17717608095841868670396,-24297487893222034999088,-22806458148908992209456,-19304232270762659544656,-20761056621480290422352,-19304232270762659544656,-22806458148908992209456,-24297487893222034999088,-17717608095841868670396,-11405819039512881256520,2394685920128094402376,7281323759321281075632,-6996605234684697516924,-528227415086667399596,3384094022009408967728,8782206965692334729128,9144756841110483763036,2988389963445896056368,1201393607010748806532,-878872106130312744688,-878872106130312744688,1201393607010748806532,2988389963445896056368,9144756841110483763036,8782206965692334729128,3384094022009408967728,-528227415086667399596,-6996605234684697516924,-4683363013093686364288,-4105673101122313793952,-294951509508444361276,4536628524500607339880,13443881612538712452936,17087310544598773844772,17991485890003239928764,18629701206356156038252,17823278905200654434232,18629701206356156038252,17991485890003239928764,17087310544598773844772,13443881612538712452936,4536628524500607339880,-294951509508444361276,-4105673101122313793952,-4683363013093686364288,3952832659336623355144,6990936280994782242128,5386576300132909154308,-5383763080923657238304,-15253649307096297253316,-19179486282290479472540,-19761009806582646848972,-17979853011588092304920,-17181913142229820969496,-17181913142229820969496,-17979853011588092304920,-19761009806582646848972,-19179486282290479472540,-15253649307096297253316,-5383763080923657238304,5386576300132909154308,6990936280994782242128,3952832659336623355144]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h74 : benchStep sparseNeighbors 171 v73 (888548559228200332101040) 0 = v74 := by decide +kernel
private def v75 : Array Int := #[17919255584473194017408,41442297988832738863164,41442297988832738863164,-22264612101076425107740,-25951111369378498187344,-22264612101076425107740,1266382443516655724156,-15736949038098903802288,-15736949038098903802288,1266382443516655724156,8584057377607976919492,23576048855475429105280,28962552589312656047880,23576048855475429105280,8584057377607976919492,-8235484292330310436180,-13064730075634044866288,-6306915410713990658184,-6306915410713990658184,-13064730075634044866288,-8235484292330310436180,6283816361082395199548,-2186494602069940227608,-12730207945897729818248,-14763867143586621911320,-12730207945897729818248,-2186494602069940227608,6283816361082395199548,97789803829507345620,8998768269804835926272,14486000286035638223200,15611855201073385809832,15611855201073385809832,14486000286035638223200,8998768269804835926272,97789803829507345620,-3809694625818465061052,-10217143052772878354216,-6202895961037378529976,-1466585664622986712048,-1020394058434770368120,-1466585664622986712048,-6202895961037378529976,-10217143052772878354216,-3809694625818465061052,6593544545847432923716,3447758882155339197480,-3073713738197829911848,-6153500566173715237344,-11824317802594222746024,-11824317802594222746024,-6153500566173715237344,-3073713738197829911848,3447758882155339197480,6593544545847432923716,-1960676013374175623724,3446722360767515225368,5763446696418378200760,9501376756249735871280,9609645942068161590984,6597662776241507048168,9609645942068161590984,9501376756249735871280,5763446696418378200760,3446722360767515225368,-1960676013374175623724,-4468053080137106769604,-5916272717573592374400,-6502283903167828069272,-5590510843254688187936,12478895497392385704,1423084653780835161128,1423084653780835161128,12478895497392385704,-5590510843254688187936,-6502283903167828069272,-5916272717573592374400,-4468053080137106769604,2918736889452011223468,3865194933881494094504,4196248660882608095296,-1240383217596576607088,-5242663419858848362120,-6182521603313843847384,-7319385506768488082296,-6182521603313843847384,-5242663419858848362120,-1240383217596576607088,4196248660882608095296,3865194933881494094504,2918736889452011223468,1339557904351458783940,837604027848346518032,2858243375880740453272,6006232515964547685096,5416236074754947050600,4725444283869201991896,3827566811938182916712,3827566811938182916712,4725444283869201991896,5416236074754947050600,6006232515964547685096,2858243375880740453272,837604027848346518032,1339557904351458783940,-1238661222391530226308,-2651577720089537253440,-7299463963013021866664,-6980181927439863398424,-3558340776782119864888,-911864806083626455856,1337926960983713029248,2135506620293437096880,1337926960983713029248,-911864806083626455856,-3558340776782119864888,-6980181927439863398424,-7299463963013021866664,-2651577720089537253440,-1238661222391530226308,-2035939769981386482204,1662873856143328773584,3484523446213043453992,1385933864804462596664,286693097211813413720,-1678999159407780865440,-3379985465996672475416,-3289787279805703432680,-3289787279805703432680,-3379985465996672475416,-1678999159407780865440,286693097211813413720,1385933864804462596664,3484523446213043453992,1662873856143328773584,-2035939769981386482204,-158509395475605713604,-125634591245804245648,3289635249510287030064,4677818702712057296896,5117767286515422950960,4628018218225205879592,2165932503240835592032,975520142266417150424,1137831915992044648136,975520142266417150424,2165932503240835592032,4628018218225205879592,5117767286515422950960,4677818702712057296896,3289635249510287030064,-125634591245804245648,-158509395475605713604,2307573267901095877840,550372845253532351212,-2793451410559633151404,-5625395991971225120404,-6582739226174816918028,-4483466956541457804580,-2080542859276558003924,-321735852453071851452,1291213957738897198068,1291213957738897198068,-321735852453071851452,-2080542859276558003924,-4483466956541457804580,-6582739226174816918028,-5625395991971225120404,-2793451410559633151404,550372845253532351212,2307573267901095877840]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h75 : benchStep sparseNeighbors 171 v74 (11115060567891258665248) 0 = v75 := by decide +kernel
private def v76 : Array Int := #[-19522191253354792706456,11145830102851009585488,11145830102851009585488,1020620024871992597688,6881473699314819906272,1020620024871992597688,-5841454906091922885256,-10147688620249086220056,-10147688620249086220056,-5841454906091922885256,3542216931027729526968,3704397885990349364768,3064368813325069289616,3704397885990349364768,3542216931027729526968,-383350939013612974856,2701003982071434884552,5672880868955697899120,5672880868955697899120,2701003982071434884552,-383350939013612974856,-1325420820765907391896,-4261837396939215771696,-6224151744895573630368,-6850536311076669333200,-6224151744895573630368,-4261837396939215771696,-1325420820765907391896,1255746952295887710552,2261072835067343656568,2024439297250186448224,116800674566915223296,116800674566915223296,2024439297250186448224,2261072835067343656568,1255746952295887710552,-78049820940598887400,-541987369263991033504,2573825534073063934016,4896747098868937151568,4641903467712352703520,4896747098868937151568,2573825534073063934016,-541987369263991033504,-78049820940598887400,1124110603730213738072,-1296837813755846977272,-3860957245160518852016,-3456490468134520437632,-4257489373516026424384,-4257489373516026424384,-3456490468134520437632,-3860957245160518852016,-1296837813755846977272,1124110603730213738072,-344058891095750994920,1425517490305554254560,1229349514552244125072,567846386357698840320,-443215286998467517088,-1583174413490451987824,-443215286998467517088,567846386357698840320,1229349514552244125072,1425517490305554254560,-344058891095750994920,-1093016907614262680152,-1422847041147493047432,659250939643644352000,2291971807542253419264,3518411485671352225952,4140965157505564256304,4140965157505564256304,3518411485671352225952,2291971807542253419264,659250939643644352000,-1422847041147493047432,-1093016907614262680152,1574303785944192626872,426507156353007146064,-929269012611214817888,-1716740914679261788336,-2859256410043567214208,-2573474281541723988976,-1863740275189651539088,-2573474281541723988976,-2859256410043567214208,-1716740914679261788336,-929269012611214817888,426507156353007146064,1574303785944192626872,-133898025180709738248,1030691420463145435080,625634248124111127840,691822189699735728768,-221575420487421612960,-1755319981579475668800,-1475462432997796894944,-1475462432997796894944,-1755319981579475668800,-221575420487421612960,691822189699735728768,625634248124111127840,1030691420463145435080,-133898025180709738248,-1685085729576136178120,-1213565950848374563424,-1065454932782807629904,-320701885933577582800,2138115795000037429696,2862281917421288866000,3106880164214819641536,3751412986232385026560,3106880164214819641536,2862281917421288866000,2138115795000037429696,-320701885933577582800,-1065454932782807629904,-1213565950848374563424,-1685085729576136178120,140068647030388588024,722345392015072276456,1065219990067576577104,-712843357800548149520,-1085802494084672701536,-769547230184563910816,-1401271638806144982272,-1082987106266763983408,-1082987106266763983408,-1401271638806144982272,-769547230184563910816,-1085802494084672701536,-712843357800548149520,1065219990067576577104,722345392015072276456,140068647030388588024,696371751927437501200,514981374890522807648,1280734011291767007016,1069724628897173993248,-87742299762735535736,-672616088257724717232,-1857724976642460166216,-2396530221283670321312,-2046106359600778168376,-2396530221283670321312,-1857724976642460166216,-672616088257724717232,-87742299762735535736,1069724628897173993248,1280734011291767007016,514981374890522807648,696371751927437501200,391863449777926637608,-770022129379947232816,-1911022488453209984776,-1408736684512105742472,-313276959285202677128,1082503419289253908600,1988747912471511815592,2352123743969591936600,3082830163544287145176,3082830163544287145176,2352123743969591936600,1988747912471511815592,1082503419289253908600,-313276959285202677128,-1408736684512105742472,-1911022488453209984776,-770022129379947232816,391863449777926637608]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h76 : benchStep sparseNeighbors 171 v75 (-102406787231020270432784) 0 = v76 := by decide +kernel
private def v77 : Array Int := #[-6342905252181106893536,-474267426316970617008,-474267426316970617008,2038160275824820386448,4037523014947831926240,2038160275824820386448,-1880453778359014730632,-1318283102838777946968,-1318283102838777946968,-1880453778359014730632,180596022956248389208,-1008672930961077505056,-1540819730606077912336,-1008672930961077505056,180596022956248389208,655962695394041247928,2050155605125374413936,2067963494370308474488,2067963494370308474488,2050155605125374413936,655962695394041247928,-1128368548589597379432,-946407390286129007776,-597248885171650649704,-868940402745921015904,-597248885171650649704,-946407390286129007776,-1128368548589597379432,315614824096846343768,-275233803349976104304,-637542999258529436616,-1394797517573851436960,-1394797517573851436960,-637542999258529436616,-275233803349976104304,315614824096846343768,541032373006263437848,854800441579330584448,1322824148627436933208,1642989131951971447040,1512116799839651900960,1642989131951971447040,1322824148627436933208,854800441579330584448,541032373006263437848,-293429035486642605032,-702016826777096655216,-924294216171351549000,-523242886375312867584,-201718975558176511840,-201718975558176511840,-523242886375312867584,-924294216171351549000,-702016826777096655216,-293429035486642605032,33764145274012265048,-51032688072988804480,-213208435067214963144,-720930192527657036448,-1069931225606383527264,-1119479006017859370336,-1069931225606383527264,-720930192527657036448,-213208435067214963144,-51032688072988804480,33764145274012265048,233905010053955730584,144930774980977259664,877981843962082145240,1398861001502110540800,1124837372821757795616,1195772385956621449280,1195772385956621449280,1124837372821757795616,1398861001502110540800,877981843962082145240,144930774980977259664,233905010053955730584,230283644021180162744,-214503506841521355680,-736373422006256481096,-367055906256570145024,-456727305074277413856,-294402456633574834784,184056885932086744768,-294402456633574834784,-456727305074277413856,-367055906256570145024,-736373422006256481096,-214503506841521355680,230283644021180162744,-293656474017172679592,213526281609418969200,-166405064811711720680,-424537190587327244448,-639097404181242646880,-1160606463434401203552,-809703820861443423712,-809703820861443423712,-1160606463434401203552,-639097404181242646880,-424537190587327244448,-166405064811711720680,213526281609418969200,-293656474017172679592,-485049936983623437192,-66181884993859257632,474434464072332844280,591471448155855805344,1156477076430788786656,1097281688157250896384,898653744003492363136,1096861249900517526368,898653744003492363136,1097281688157250896384,1156477076430788786656,591471448155855805344,474434464072332844280,-66181884993859257632,-485049936983623437192,248612789256896407184,102352342855744238248,80939790772282933872,-424756993599042879624,-425335066939112466408,-17017485369676271560,-137627452741349874216,-68602175510152787272,-68602175510152787272,-137627452741349874216,-17017485369676271560,-425335066939112466408,-424756993599042879624,80939790772282933872,102352342855744238248,248612789256896407184,276891342318890800464,158475184431508155104,52512212905029927208,-176645300001248520736,-632310851241720343568,-729565668913666590112,-899093522091000179440,-953136173802268218496,-793374328012294319088,-953136173802268218496,-899093522091000179440,-729565668913666590112,-632310851241720343568,-176645300001248520736,52512212905029927208,158475184431508155104,276891342318890800464,-73650377452509731616,-307805911857323038320,-383043427709763160624,126159192450528338360,655749063911586623640,915112565165848885496,904286098358660961752,817322878089668473240,992317326629430592088,992317326629430592088,817322878089668473240,904286098358660961752,915112565165848885496,655749063911586623640,126159192450528338360,-383043427709763160624,-307805911857323038320,-73650377452509731616]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h77 : benchStep sparseNeighbors 171 v76 (-28634565457883126064512) 0 = v77 := by decide +kernel
private def v78 : Array Int := #[-216515168734073188384,-741489387725425197856,-741489387725425197856,364518707433068631632,491219493338143644944,364518707433068631632,-108199735018786676368,327453748007704217696,327453748007704217696,-108199735018786676368,-183008408800676573824,-440841489351939312304,-517985078859093955072,-440841489351939312304,-183008408800676573824,155975689205896415936,352193006301740949088,102437150010955805424,102437150010955805424,352193006301740949088,155975689205896415936,-250063674145217520384,67724064149662091808,270430789631251991168,151834183249612775648,270430789631251991168,67724064149662091808,-250063674145217520384,-7769537353979461440,-219079523830641962400,-247874315802198818496,-343423872958329191184,-343423872958329191184,-247874315802198818496,-219079523830641962400,-7769537353979461440,174969403412437667968,277926499432122406304,137475668376132073984,77638569701218581168,92945277639886996480,77638569701218581168,137475668376132073984,277926499432122406304,174969403412437667968,-178252996569809756800,-86131560212603899360,18226249459485995264,48938670715839755696,240733838233891070976,240733838233891070976,48938670715839755696,18226249459485995264,-86131560212603899360,-178252996569809756800,34374061475301580736,-151977533113882553440,-121431078084901359104,-206978388896394570576,-244761301700626541312,-151755630415877179648,-244761301700626541312,-206978388896394570576,-121431078084901359104,-151977533113882553440,34374061475301580736,194475057434648331776,143741382369283499616,176121325080057406720,244897377858120382384,52642207616839177728,20853956452648257280,20853956452648257280,52642207616839177728,244897377858120382384,176121325080057406720,143741382369283499616,194475057434648331776,-60728689195319335488,-80132776152436079584,-149589049554071060928,20107523615088899760,62536143818079506176,77629055340343948544,183332216923206381568,77629055340343948544,62536143818079506176,20107523615088899760,-149589049554071060928,-80132776152436079584,-60728689195319335488,-107421896346883562880,-36028822570752006560,-95981925597497462400,-160983272669136401680,-155168100764536323840,-203995554589795059712,-85140861093322827776,-85140861093322827776,-203995554589795059712,-155168100764536323840,-160983272669136401680,-95981925597497462400,-36028822570752006560,-107421896346883562880,-8873226898391291792,92546468308982868816,228593577132943850480,189877224565927319776,182765989235748072432,100782014707611153584,17603025510421134000,40695495263792304304,17603025510421134000,100782014707611153584,182765989235748072432,189877224565927319776,228593577132943850480,92546468308982868816,-8873226898391291792,52668932622519756624,-10691844611765271456,-38285158761043648256,-87445515181609747216,-55702474537461492864,62137053902910572864,58086075387645802752,42774863837944690432,42774863837944690432,58086075387645802752,62137053902910572864,-55702474537461492864,-87445515181609747216,-38285158761043648256,-10691844611765271456,52668932622519756624,25631684378571792352,-10480652230524825840,-91762217200948015776,-141707584801335400112,-185441400375634947744,-154358262116999413728,-115737804378631519392,-89057273635698094688,-58842045365980827360,-89057273635698094688,-115737804378631519392,-154358262116999413728,-185441400375634947744,-141707584801335400112,-91762217200948015776,-10480652230524825840,25631684378571792352,-30914569538432237856,-21327278411873936672,29340677929743382352,148572549105604869488,232315606373408359552,198158642114860651712,103776252250850589184,44373729094823155904,63129702904536527744,63129702904536527744,44373729094823155904,103776252250850589184,198158642114860651712,232315606373408359552,148572549105604869488,29340677929743382352,-21327278411873936672,-30914569538432237856]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h78 : benchStep sparseNeighbors 171 v77 (732019683899868045632) 0 = v78 := by decide +kernel
private def v79 : Array Int := #[242970680952053174208,-102266355688286109664,-102266355688286109664,-31015881398364011584,-99033864569304697056,-31015881398364011584,68122557288156963200,116165645549096550528,116165645549096550528,68122557288156963200,-40872528863088623648,-27109318358156233056,-21901182666558578368,-27109318358156233056,-40872528863088623648,-13155012494491053312,-27282205154849581792,-81931439017471746048,-81931439017471746048,-27282205154849581792,-13155012494491053312,-3149307829062916096,61581971360831054912,82890214951443612288,58888133367757210816,82890214951443612288,61581971360831054912,-3149307829062916096,-16247295131299408512,-22581295343479228224,-9234304930706415456,1550631461442334784,1550631461442334784,-9234304930706415456,-22581295343479228224,-16247295131299408512,5772405295729288704,17690699850830414016,-44223850324174042464,-71204733794778112544,-50102930046439078080,-71204733794778112544,-44223850324174042464,17690699850830414016,5772405295729288704,-28765628438747204096,19460544535452400192,49799811330194406944,22334635173706609504,63739424174332683360,63739424174332683360,22334635173706609504,49799811330194406944,19460544535452400192,-28765628438747204096,7985910120239521152,-31578865942672528192,-5842529825217239008,-1487874135242589344,4434653706946511456,33652985971825573888,4434653706946511456,-1487874135242589344,-5842529825217239008,-31578865942672528192,7985910120239521152,37253978496829665280,23271085169617625280,-14251376910362191712,-17002266851230939296,-45823157127829017504,-62059495783465955840,-62059495783465955840,-45823157127829017504,-17002266851230939296,-14251376910362191712,23271085169617625280,37253978496829665280,-29108437635423317248,-4112047113708033984,2872256645359862432,17814423768513508832,36112509076061024864,30228109127655435264,26684301399338756096,30228109127655435264,36112509076061024864,17814423768513508832,2872256645359862432,-4112047113708033984,-29108437635423317248,-13084270355479765024,-23125241850209721056,-8263119247524378496,-7988338499340555200,1212844117596170560,18241277518596590688,30123377354645880928,30123377354645880928,18241277518596590688,1212844117596170560,-7988338499340555200,-8263119247524378496,-23125241850209721056,-13084270355479765024,27101659972853791104,27292627944108069536,24682270764007324160,11246378382986818752,-19057554794685172160,-38571511317605801504,-46797966486123936416,-49525943489914006688,-46797966486123936416,-38571511317605801504,-19057554794685172160,11246378382986818752,24682270764007324160,27292627944108069536,27101659972853791104,-4414039362109596736,-4185854159405156224,-10467116353731715264,-2665816776604318720,7535090030341856384,15835538297912602784,18501879944557936800,11260140998125009440,11260140998125009440,18501879944557936800,15835538297912602784,7535090030341856384,-2665816776604318720,-10467116353731715264,-4185854159405156224,-4414039362109596736,-10053567558311243744,-16140045293752292576,-23252013369320893824,-22046136040223129952,-8739588149137042656,7190268976893853760,24957574883532612288,33784521480337830080,33694586213566246976,33784521480337830080,24957574883532612288,7190268976893853760,-8739588149137042656,-22046136040223129952,-23252013369320893824,-16140045293752292576,-10053567558311243744,4304405966697855680,13577140539358111008,25002401262258091200,28186482300868326016,19582206043495173344,-3707803868375412736,-27563695285947125504,-37889122858942497152,-40395887002319238400,-40395887002319238400,-37889122858942497152,-27563695285947125504,-3707803868375412736,19582206043495173344,28186482300868326016,25002401262258091200,13577140539358111008,4304405966697855680]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h79 : benchStep sparseNeighbors 171 v78 (1725949456402903569920) 0 = v79 := by decide +kernel
private def v80 : Array Int := #[44237511106727768384,10654579296098355904,10654579296098355904,-17012017420337292992,-34233183075107141440,-17012017420337292992,17167916929487682240,5227955844869993664,5227955844869993664,17167916929487682240,576021280660095040,12300847135284983872,14249776346937142848,12300847135284983872,576021280660095040,-9722070486170066624,-18596112420932988864,-16445796877835316160,-16445796877835316160,-18596112420932988864,-9722070486170066624,9598368391561364864,7488089198854417408,3572787087002857216,5018814790828402048,3572787087002857216,7488089198854417408,9598368391561364864,-2267498025982441600,6417912996418686400,8012938311285618752,12787011008719551808,12787011008719551808,8012938311285618752,6417912996418686400,-2267498025982441600,-7861679183763798400,-8019679637576583360,-13195187714232325760,-15936394491837908352,-11829356318006188800,-15936394491837908352,-13195187714232325760,-8019679637576583360,-7861679183763798400,1639994008748681856,7075892270117138368,7931625275355552896,1057430957278857408,2854035185594187584,2854035185594187584,1057430957278857408,7931625275355552896,7075892270117138368,1639994008748681856,180569285027558272,1858004650982911808,4939972026138558592,7901146406570332096,10356518273327304064,12229164195626477952,10356518273327304064,7901146406570332096,4939972026138558592,1858004650982911808,180569285027558272,-1963489459274204800,-1830144704313705024,-10465897035629709952,-13478005154076503872,-9774364859276512896,-12882602705528696640,-12882602705528696640,-9774364859276512896,-13478005154076503872,-10465897035629709952,-1830144704313705024,-1963489459274204800,-3067580822567854784,2900521578649736192,6470627167195974720,955627578083371648,4671230553301748544,3278812437347279232,-3416018602329279296,3278812437347279232,4671230553301748544,955627578083371648,6470627167195974720,2900521578649736192,-3067580822567854784,2160608431328822336,-2592975644020101056,3575278329095695104,5825228872246809920,6550805751539595520,12307361872228773696,8953155424198719872,8953155424198719872,12307361872228773696,6550805751539595520,5825228872246809920,3575278329095695104,-2592975644020101056,2160608431328822336,5608464067113551552,921448018034757696,-5982287900975245248,-5757468523805244032,-10729998988108908224,-12063981402145807744,-9970778991594390336,-10828896266706092096,-9970778991594390336,-12063981402145807744,-10729998988108908224,-5757468523805244032,-5982287900975245248,921448018034757696,5608464067113551552,-3277807038614901440,121073538047362240,-174921637438105024,2210898634244111424,3809225937366741760,555747723035285568,468297856178316672,917218660549080192,917218660549080192,468297856178316672,555747723035285568,3809225937366741760,2210898634244111424,-174921637438105024,121073538047362240,-3277807038614901440,-2672538149805922624,-3325932647530688320,349731716014123200,2644153695569528896,5887808365528022080,8317115908327490560,9859390554812600768,10129172178520069952,9297550952287202240,10129172178520069952,9859390554812600768,8317115908327490560,5887808365528022080,2644153695569528896,349731716014123200,-3325932647530688320,-2672538149805922624,3523572981046867264,3113194376892410560,2371564177153250624,-713542103790759232,-6307045756867259328,-9530808414695141056,-9449082866891443840,-9217485924395921536,-10805902167357658496,-10805902167357658496,-9217485924395921536,-9449082866891443840,-9530808414695141056,-6307045756867259328,-713542103790759232,2371564177153250624,3113194376892410560,3523572981046867264]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h80 : benchStep sparseNeighbors 171 v79 (248770222483299987712) 0 = v80 := by decide +kernel
private def v81 : Array Int := #[-58278836697254528,3646889907381689856,3646889907381689856,-1182731004651109632,-2258964558737886848,-1182731004651109632,1092806840477779584,-2298704238864631808,-2298704238864631808,1092806840477779584,1150581157669610624,2179761103186608768,2166012204639322752,2179761103186608768,1150581157669610624,-933633549857111552,-2230122662203029248,100316061285080960,100316061285080960,-2230122662203029248,-933633549857111552,1916433683120595584,-716176120834528256,-1735055989080315008,-171997564225814272,-1735055989080315008,-716176120834528256,1916433683120595584,134922566639669504,1617030523910050304,1134218084925278720,1625800387992332672,1625800387992332672,1134218084925278720,1617030523910050304,134922566639669504,-1571291384693204736,-1898934382087188096,-536166589075776256,-313128569360299008,-590696595048337920,-313128569360299008,-536166589075776256,-1898934382087188096,-1571291384693204736,1252787022363810048,488237139885323392,-240425691704022656,-88257065222857472,-1268602198017270144,-1268602198017270144,-88257065222857472,-240425691704022656,488237139885323392,1252787022363810048,-295635503856316160,1540385850088522112,822766413319721344,1033176518747256192,1384809180264645504,655901506785590016,1384809180264645504,1033176518747256192,822766413319721344,1540385850088522112,-295635503856316160,-1816634663204265344,-1019663813047733760,-1083918435989392128,-1772285330812211968,-152900189058536576,-208491260833427584,-208491260833427584,-152900189058536576,-1772285330812211968,-1083918435989392128,-1019663813047733760,-1816634663204265344,504664906684252672,591714866115804160,960614618132197888,-426009845422085120,-159762374153996672,-141238317405246720,-1301269687965395072,-141238317405246720,-159762374153996672,-426009845422085120,960614618132197888,591714866115804160,504664906684252672,869355618560353408,507987633565911296,863645549291930496,1064871314000484736,965468485605987840,1419243772647145088,323635873145011072,323635873145011072,1419243772647145088,965468485605987840,1064871314000484736,863645549291930496,507987633565911296,869355618560353408,-74677051203959168,-860039145943715200,-1817740823888885888,-1291655116130795264,-1080441641762619008,-818564776721327104,-246843855697009408,-200809813693180544,-246843855697009408,-818564776721327104,-1080441641762619008,-1291655116130795264,-1817740823888885888,-860039145943715200,-74677051203959168,-268933192175697152,100982477578737664,265017700934638208,426509936245698432,484103119220757376,-339950133569566208,-573231276823161600,12564389234186624,12564389234186624,-573231276823161600,-339950133569566208,484103119220757376,426509936245698432,265017700934638208,100982477578737664,-268933192175697152,33027671793688064,5218619686322560,922395022010589184,1252929217690133120,1143540003945472256,1132281299156065280,803764874773797376,519069932073619840,480977343422983296,519069932073619840,803764874773797376,1132281299156065280,1143540003945472256,1252929217690133120,922395022010589184,5218619686322560,33027671793688064,440656227086487936,-103333639136493056,-576548658414913792,-941596168130356608,-1712388457388349312,-1551204349903190528,-571787875950971264,-266422300916431616,-596664960946307840,-596664960946307840,-266422300916431616,-571787875950971264,-1551204349903190528,-1712388457388349312,-941596168130356608,-576548658414913792,-103333639136493056,440656227086487936]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h81 : benchStep sparseNeighbors 171 v80 (-21367437428893966336) 0 = v81 := by decide +kernel
private def v82 : Array Int := #[-687440434574258176,146915507295438848,146915507295438848,182027950256950784,330909327731896832,182027950256950784,-151092982659522048,-301819653949917184,-301819653949917184,-151092982659522048,108811731604247552,-19110636995867136,-37254148785884160,-19110636995867136,108811731604247552,120716057752648704,45792662369345536,308913153601853952,308913153601853952,45792662369345536,120716057752648704,102143419858080000,-231129909184531200,-257961813060679424,-17879079605802752,-257961813060679424,-231129909184531200,102143419858080000,63238440250253056,34297242688051200,-57696356448535552,-50860244797154816,-50860244797154816,-57696356448535552,34297242688051200,63238440250253056,-22987653198385152,-107693435037960448,210502900460961792,276296025553369600,88139241229527040,276296025553369600,210502900460961792,-107693435037960448,-22987653198385152,161696101424324608,-94712172712361984,-179177964433520896,59662650854533632,-219973740598529024,-219973740598529024,59662650854533632,-179177964433520896,-94712172712361984,161696101424324608,-43125603799666944,164572822675412736,-34829949784525056,-46292683213261824,-29172687599245568,-184568557172104448,-29172687599245568,-46292683213261824,-34829949784525056,164572822675412736,-43125603799666944,-218919544103993088,-103473268713449472,105807892258410496,33352087442967040,136208415807018752,236811231787629568,236811231787629568,136208415807018752,33352087442967040,105807892258410496,-103473268713449472,-218919544103993088,152423455037803520,614231422293248,-9360365050991616,-25011723216930304,-107721424444947456,-79543866219199744,-52187410187326464,-79543866219199744,-107721424444947456,-25011723216930304,-9360365050991616,614231422293248,152423455037803520,77936343102489600,151600970819739648,15792491794716928,-8377950285383168,-663551412398080,-77304965226580992,-147282028968675584,-147282028968675584,-77304965226580992,-663551412398080,-8377950285383168,15792491794716928,151600970819739648,77936343102489600,-158634241980321280,-149074444453204480,-88533442036332032,-59052546892633856,64272892405541376,144245350400776704,162838167788673536,178712813364376576,162838167788673536,144245350400776704,64272892405541376,-59052546892633856,-88533442036332032,-149074444453204480,-158634241980321280,64551717854789120,-11018046691821568,25036683692557312,36194101771319808,-9715652115744512,-52088402156487680,-69959569906298880,-8273281482561792,-8273281482561792,-69959569906298880,-52088402156487680,-9715652115744512,36194101771319808,25036683692557312,-11018046691821568,64551717854789120,73608015460620288,107589681655910912,106003189344561152,103478037617692160,32230765021114368,-31534361483700992,-100040356030445568,-139011931254933760,-130061279277002752,-139011931254933760,-100040356030445568,-31534361483700992,32230765021114368,103478037617692160,106003189344561152,107589681655910912,73608015460620288,-70305967342804992,-97646139848415232,-117316165569937920,-113612876102540800,-96331296397941760,-8355030237783040,118419523110240512,154381969950138112,136960013633863680,136960013633863680,154381969950138112,118419523110240512,-8355030237783040,-96331296397941760,-113612876102540800,-117316165569937920,-97646139848415232,-70305967342804992]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h82 : benchStep sparseNeighbors 171 v81 (-7981220249337637888) 0 = v82 := by decide +kernel
private def v83 : Array Int := #[-53849557752713216,-27587649289971712,-27587649289971712,24912198417896448,54247607204944896,24912198417896448,-30090609084585984,3659855597657088,3659855597657088,-30090609084585984,-3694899533394944,-26649237819876352,-24034274687860736,-26649237819876352,-3694899533394944,25617904647141888,30238583717672448,22500137522966016,22500137522966016,30238583717672448,25617904647141888,-12878168493578240,-12708786841089536,-2859774064824832,182191488039424,-2859774064824832,-12708786841089536,-12878168493578240,5759574309785600,-20634940101732352,-18855798339982848,-19962227129275904,-19962227129275904,-18855798339982848,-20634940101732352,5759574309785600,22528933924255232,11160793054998016,25688163175937536,29774450700803072,10924080315371520,29774450700803072,25688163175937536,11160793054998016,22528933924255232,3747392964998656,-18420078354654208,-13362689432613888,12181850169774080,-9617067732448768,-9617067732448768,12181850169774080,-13362689432613888,-18420078354654208,3747392964998656,3876111282294784,-8637001327268352,-16450017982354432,-13957447712772096,-18152682534713344,-24670392820290048,-18152682534713344,-13957447712772096,-16450017982354432,-8637001327268352,3876111282294784,6438813946980352,-410566598535168,25249603352483328,28160527405764608,7432657753942016,27547126416772096,27547126416772096,7432657753942016,28160527405764608,25249603352483328,-410566598535168,6438813946980352,11232001240529408,-11936260216174080,-14648326740342272,13036688507657216,-12963602825123328,-11476181232882176,19970673199508480,-11476181232882176,-12963602825123328,13036688507657216,-14648326740342272,-11936260216174080,11232001240529408,-3684260575982592,9158634867766784,-13109102023307776,-14022802372695552,-9897820367523840,-28127352855770624,-14767289448732672,-14767289448732672,-28127352855770624,-9897820367523840,-14022802372695552,-13109102023307776,9158634867766784,-3684260575982592,-17604430187747328,-3611733093688320,20497256732495360,9632441534118400,14347247538129408,27094571492449280,20138318181036032,14565714674872320,20138318181036032,27094571492449280,14347247538129408,9632441534118400,20497256732495360,-3611733093688320,-17604430187747328,11545408444388352,-4527413885707264,-2950604447784960,3443845286653440,-9977551334846976,-2731696729871872,7669547265021440,-5755080767747072,-5755080767747072,7669547265021440,-2731696729871872,-9977551334846976,3443845286653440,-2950604447784960,-4527413885707264,11545408444388352,4189292319479808,18182570549795840,-5842685398139904,-10479432670929920,-6264200846158336,-19549152409105920,-19792771741042688,-16992503112307200,-20650398207263744,-16992503112307200,-19792771741042688,-19549152409105920,-6264200846158336,-10479432670929920,-5842685398139904,18182570549795840,4189292319479808,-24038124387794944,-6424435796211712,2333855049516032,-4166235005626368,13740896298482688,22784630249712128,14452222198208512,16327249458724864,22268773052065280,22268773052065280,16327249458724864,14452222198208512,22784630249712128,13740896298482688,-4166235005626368,2333855049516032,-6424435796211712,-24038124387794944]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h83 : benchStep sparseNeighbors 171 v82 (-347680572343590912) 0 = v83 := by decide +kernel
private def v84 : Array Int := #[42748915245056,-2277401419843584,-2277401419843584,229204428044288,1968809451163648,229204428044288,-1772083337717760,2045539628175360,2045539628175360,-1772083337717760,-883358539648000,-1421206467546112,-978489398506496,-1421206467546112,-883358539648000,956728849609728,2205343910922240,-622373843884032,-622373843884032,2205343910922240,956728849609728,-1966247985894400,627807364696064,1394100418329600,-643727342269440,1394100418329600,627807364696064,-1966247985894400,176618383942656,-1834223133929472,-703114260182016,-797077029869568,-797077029869568,-703114260182016,-1834223133929472,176618383942656,2247681975128064,1558963520977920,263666051246080,359000459375616,390311678156800,359000459375616,263666051246080,1558963520977920,2247681975128064,-652034475372544,-1012588797984768,203262350928896,372726464192512,440238098496512,440238098496512,372726464192512,203262350928896,-1012588797984768,-652034475372544,1138638986175488,-2407555335767040,-967086069060608,-190354620200960,-1083273925022720,-445247700780032,-1083273925022720,-190354620200960,-967086069060608,-2407555335767040,1138638986175488,2761285708114944,342940297973760,1051303264921600,2347881093832704,-842260482954240,651200782337024,651200782337024,-842260482954240,2347881093832704,1051303264921600,342940297973760,2761285708114944,-23071977409536,-1338545306908672,-1192439350572032,1877578452562944,-871480788812800,-907787759404032,2607311470314496,-907787759404032,-871480788812800,1877578452562944,-1192439350572032,-1338545306908672,-23071977409536,-825527173139456,-612097936128000,-1319056194831360,-638871551268864,-635250515353600,-1872004200776704,303882518031360,303882518031360,-1872004200776704,-635250515353600,-638871551268864,-1319056194831360,-612097936128000,-825527173139456,-277999110989824,889182503040000,2563482123757568,1178893826427904,97142221629440,1398243031020544,680110360092672,-768104070887424,680110360092672,1398243031020544,97142221629440,1178893826427904,2563482123757568,889182503040000,-277999110989824,240018795821056,-281474133176320,-520163029316608,457908966893568,-1121515626234880,-208109189395456,1960837322516480,-1024401966388224,-1024401966388224,1960837322516480,-208109189395456,-1121515626234880,457908966893568,-520163029316608,-281474133176320,240018795821056,-734581189822464,1274020733325312,-1607260410736640,-2038984112573440,-36764580034560,-1529368203999232,-824333329330176,67319059758080,-957621655977984,67319059758080,-824333329330176,-1529368203999232,-36764580034560,-2038984112573440,-1607260410736640,1274020733325312,-734581189822464,-2235143476731904,667593530996736,1749214349817856,-247366721071104,1874761726997504,2379765241426944,-230044441711616,-64279603076096,953121191219200,953121191219200,-64279603076096,-230044441711616,2379765241426944,1874761726997504,-247366721071104,1749214349817856,667593530996736,-2235143476731904]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h84 : benchStep sparseNeighbors 171 v83 (55218047495188480) 0 = v84 := by decide +kernel
private def v85 : Array Int := #[77089030860800,-36638625390592,-36638625390592,-35135678222336,-5314727247872,-35135678222336,-29820950974464,71774303612928,71774303612928,-29820950974464,-31217044731904,-5421580658688,3918633490432,-5421580658688,-31217044731904,-16455249924096,51697781557248,-66352722954240,-66352722954240,51697781557248,-16455249924096,-73068535681024,52587798855680,66858799413248,-50700910848000,66858799413248,52587798855680,-73068535681024,6174376282112,-42306925213696,13274129848320,-506076459008,-506076459008,13274129848320,-42306925213696,6174376282112,70958631563264,44416829331456,-43384598636544,-33248997959680,4323056005120,-33248997959680,-43384598636544,44416829331456,70958631563264,-33823172448256,-16768033165312,25326549170176,-7461585176576,33755074418688,33755074418688,-7461585176576,25326549170176,-16768033165312,-33823172448256,44636194949120,-98826793347072,-8052044269568,31249431916544,-13697458909184,16329911621632,-13697458909184,31249431916544,-8052044269568,-98826793347072,44636194949120,119961999831040,12687965964288,1319088969728,57699756455936,-53815217270784,-20057615509504,-20057615509504,-53815217270784,57699756455936,1319088969728,12687965964288,119961999831040,-14884708061184,-42439452852224,-24651037550592,61142152747008,-31843412092928,-23350701860864,94591081928704,-23350701860864,-31843412092928,61142152747008,-24651037550592,-42439452852224,-14884708061184,-23986521487360,-53536025491456,-39578194692096,6868439863296,-9392835645440,-32283154425856,43408317370368,43408317370368,-32283154425856,-9392835645440,6868439863296,-39578194692096,-53536025491456,-23986521487360,22199992545280,46220741007360,74668136085504,39089939945472,-26610024804352,22725998712832,-1547366483968,-80818176528384,-1547366483968,22725998712832,-26610024804352,39089939945472,74668136085504,46220741007360,22199992545280,-20033700663296,-2200518856704,-17145062795264,24948602025984,-40296958478336,-18994584397824,88827965757440,-41860950886400,-41860950886400,88827965757440,-18994584397824,-40296958478336,24948602025984,-17145062795264,-2200518856704,-20033700663296,-53510416588800,33510942900224,-64752912994304,-78884047267840,22567992510464,-41001925279744,-3645055907840,43321958963200,-7923430821888,43321958963200,-3645055907840,-41001925279744,22567992510464,-78884047267840,-64752912994304,33510942900224,-53510416588800,-66987658825728,53510416588800,86987132514304,-22268446494720,56649827747840,78584501252096,-38215894978560,-33937520064512,-1461008076800,-1461008076800,-33937520064512,-38215894978560,78584501252096,56649827747840,-22268446494720,86987132514304,53510416588800,-66987658825728]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h85 : benchStep sparseNeighbors 171 v84 (4631891870547968) 0 = v85 := by decide +kernel
private def v86 : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem h86 : benchStep sparseNeighbors 171 v85 (73277250781184) 0 = v86 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem test : (benchPara sparseNeighbors 171 0 coeffs).all (· == 0) = true := by
  simp only [coeffs, benchPara, ← show v0 = (#[] : Array Int) from rfl,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86]
  decide +kernel

end A263511Cert

open A263511Cert

private theorem cornerBench_agrees (cs : List ℤ) :
    benchPara sparseNeighbors 171 0 cs = para sparseNeighbors 171 0 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [benchPara, para, ih]
    rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263511.main) := by
  apply disproof_from_corner
  rw [← cornerBench_agrees]
  exact test
