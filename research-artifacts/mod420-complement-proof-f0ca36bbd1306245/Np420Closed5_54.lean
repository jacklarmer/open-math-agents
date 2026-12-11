import Np420Tri5_54_00
import Np420Tri5_54_01
import Np420Tri5_54_02
import Np420Tri5_54_03
import Np420Tri5_54_04
import Np420Tri5_54_05
import Np420Tri5_54_06
import Np420Tri5_54_07
import Np420Tri5_54_08
import Np420Tri5_54_09
import Np420Tri5_54_10
import Np420Tri5_54_11
namespace Mod420.Check.Triples.Numeric
private def xs5_54 : List Nat := [418, 410, 404, 400, 399, 390, 380, 370, 362, 360, 355, 350, 348, 340, 334, 330, 329, 320, 310, 306, 300, 292, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 189, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 124, 120, 119, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 50, 40, 30, 26, 20, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_54 : members 420 (pool 5 54) = xs5_54 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_54 : verifyTriple 5 54 = true := by
  apply verify_of_first
  rw [domain5_54]
  apply fromEvery
  exact ⟨yes5_54_418,yes5_54_410,yes5_54_404,yes5_54_400,yes5_54_399,yes5_54_390,yes5_54_380,yes5_54_370,yes5_54_362,yes5_54_360,yes5_54_355,yes5_54_350,yes5_54_348,yes5_54_340,yes5_54_334,yes5_54_330,yes5_54_329,yes5_54_320,yes5_54_310,yes5_54_306,yes5_54_300,yes5_54_292,yes5_54_290,yes5_54_285,yes5_54_280,yes5_54_278,yes5_54_270,yes5_54_264,yes5_54_260,yes5_54_259,yes5_54_250,yes5_54_240,yes5_54_236,yes5_54_230,yes5_54_222,yes5_54_220,yes5_54_215,yes5_54_210,yes5_54_208,yes5_54_200,yes5_54_194,yes5_54_190,yes5_54_189,yes5_54_180,yes5_54_170,yes5_54_166,yes5_54_160,yes5_54_152,yes5_54_150,yes5_54_145,yes5_54_140,yes5_54_138,yes5_54_130,yes5_54_124,yes5_54_120,yes5_54_119,yes5_54_110,yes5_54_100,yes5_54_96,yes5_54_90,yes5_54_82,yes5_54_80,yes5_54_75,yes5_54_70,yes5_54_68,yes5_54_60,yes5_54_50,yes5_54_40,yes5_54_30,yes5_54_26,yes5_54_20,yes5_54_12,True.intro⟩
#print axioms closed5_54
end Mod420.Check.Triples.Numeric
