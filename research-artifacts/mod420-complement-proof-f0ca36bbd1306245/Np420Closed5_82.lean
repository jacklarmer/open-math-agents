import Np420Tri5_82_00
import Np420Tri5_82_01
import Np420Tri5_82_02
import Np420Tri5_82_03
import Np420Tri5_82_04
import Np420Tri5_82_05
import Np420Tri5_82_06
import Np420Tri5_82_07
import Np420Tri5_82_08
import Np420Tri5_82_09
import Np420Tri5_82_10
import Np420Tri5_82_11
namespace Mod420.Check.Triples.Numeric
private def xs5_82 : List Nat := [418, 410, 404, 400, 390, 380, 376, 370, 362, 360, 357, 355, 350, 340, 334, 330, 320, 310, 306, 300, 292, 290, 287, 285, 280, 278, 270, 264, 260, 250, 240, 236, 230, 222, 220, 217, 215, 210, 208, 200, 194, 190, 180, 170, 166, 160, 152, 150, 147, 145, 140, 138, 130, 124, 120, 110, 100, 96, 90, 80, 75, 70, 68, 60, 54, 50, 40, 30, 26, 20, 12, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_82 : members 420 (pool 5 82) = xs5_82 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_82 : verifyTriple 5 82 = true := by
  apply verify_of_first
  rw [domain5_82]
  apply fromEvery
  exact ⟨yes5_82_418,yes5_82_410,yes5_82_404,yes5_82_400,yes5_82_390,yes5_82_380,yes5_82_376,yes5_82_370,yes5_82_362,yes5_82_360,yes5_82_357,yes5_82_355,yes5_82_350,yes5_82_340,yes5_82_334,yes5_82_330,yes5_82_320,yes5_82_310,yes5_82_306,yes5_82_300,yes5_82_292,yes5_82_290,yes5_82_287,yes5_82_285,yes5_82_280,yes5_82_278,yes5_82_270,yes5_82_264,yes5_82_260,yes5_82_250,yes5_82_240,yes5_82_236,yes5_82_230,yes5_82_222,yes5_82_220,yes5_82_217,yes5_82_215,yes5_82_210,yes5_82_208,yes5_82_200,yes5_82_194,yes5_82_190,yes5_82_180,yes5_82_170,yes5_82_166,yes5_82_160,yes5_82_152,yes5_82_150,yes5_82_147,yes5_82_145,yes5_82_140,yes5_82_138,yes5_82_130,yes5_82_124,yes5_82_120,yes5_82_110,yes5_82_100,yes5_82_96,yes5_82_90,yes5_82_80,yes5_82_75,yes5_82_70,yes5_82_68,yes5_82_60,yes5_82_54,yes5_82_50,yes5_82_40,yes5_82_30,yes5_82_26,yes5_82_20,yes5_82_12,yes5_82_7,True.intro⟩
#print axioms closed5_82
end Mod420.Check.Triples.Numeric
