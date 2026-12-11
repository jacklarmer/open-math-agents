import Np420Tri5_12_00
import Np420Tri5_12_01
import Np420Tri5_12_02
import Np420Tri5_12_03
import Np420Tri5_12_04
import Np420Tri5_12_05
import Np420Tri5_12_06
import Np420Tri5_12_07
import Np420Tri5_12_08
import Np420Tri5_12_09
import Np420Tri5_12_10
import Np420Tri5_12_11
namespace Mod420.Check.Triples.Numeric
private def xs5_12 : List Nat := [410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 348, 340, 334, 330, 320, 310, 306, 300, 292, 290, 287, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 147, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 82, 80, 77, 75, 70, 68, 60, 54, 50, 40, 30, 26, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_12 : members 420 (pool 5 12) = xs5_12 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_12 : verifyTriple 5 12 = true := by
  apply verify_of_first
  rw [domain5_12]
  apply fromEvery
  exact ⟨yes5_12_410,yes5_12_404,yes5_12_400,yes5_12_390,yes5_12_380,yes5_12_376,yes5_12_370,yes5_12_362,yes5_12_360,yes5_12_357,yes5_12_355,yes5_12_350,yes5_12_348,yes5_12_340,yes5_12_334,yes5_12_330,yes5_12_320,yes5_12_310,yes5_12_306,yes5_12_300,yes5_12_292,yes5_12_290,yes5_12_287,yes5_12_285,yes5_12_280,yes5_12_278,yes5_12_270,yes5_12_264,yes5_12_260,yes5_12_250,yes5_12_240,yes5_12_236,yes5_12_230,yes5_12_222,yes5_12_220,yes5_12_217,yes5_12_215,yes5_12_210,yes5_12_208,yes5_12_200,yes5_12_194,yes5_12_190,yes5_12_180,yes5_12_170,yes5_12_166,yes5_12_160,yes5_12_152,yes5_12_150,yes5_12_147,yes5_12_145,yes5_12_140,yes5_12_138,yes5_12_130,yes5_12_124,yes5_12_120,yes5_12_110,yes5_12_100,yes5_12_96,yes5_12_90,yes5_12_82,yes5_12_80,yes5_12_77,yes5_12_75,yes5_12_70,yes5_12_68,yes5_12_60,yes5_12_54,yes5_12_50,yes5_12_40,yes5_12_30,yes5_12_26,yes5_12_20,True.intro⟩
#print axioms closed5_12
end Mod420.Check.Triples.Numeric
