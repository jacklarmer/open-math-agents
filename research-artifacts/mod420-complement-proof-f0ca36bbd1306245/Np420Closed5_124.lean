import Np420Tri5_124_00
import Np420Tri5_124_01
import Np420Tri5_124_02
import Np420Tri5_124_03
import Np420Tri5_124_04
import Np420Tri5_124_05
import Np420Tri5_124_06
import Np420Tri5_124_07
import Np420Tri5_124_08
import Np420Tri5_124_09
import Np420Tri5_124_10
import Np420Tri5_124_11
namespace Mod420.Check.Triples.Numeric
private def xs5_124 : List Nat := [418, 410, 404, 400, 399, 390, 380, 376, 370, 362, 360, 355, 350, 348, 340, 334, 330, 329, 320, 310, 300, 292, 290, 285, 280, 278, 270, 264, 260, 259, 250, 240, 236, 230, 222, 220, 215, 210, 208, 200, 194, 190, 189, 180, 170, 166, 160, 152, 150, 145, 140, 138, 130, 120, 110, 100, 96, 90, 82, 80, 75, 70, 68, 60, 54, 50, 49, 40, 30, 26, 20, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_124 : members 420 (pool 5 124) = xs5_124 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_124 : verifyTriple 5 124 = true := by
  apply verify_of_first
  rw [domain5_124]
  apply fromEvery
  exact ⟨yes5_124_418,yes5_124_410,yes5_124_404,yes5_124_400,yes5_124_399,yes5_124_390,yes5_124_380,yes5_124_376,yes5_124_370,yes5_124_362,yes5_124_360,yes5_124_355,yes5_124_350,yes5_124_348,yes5_124_340,yes5_124_334,yes5_124_330,yes5_124_329,yes5_124_320,yes5_124_310,yes5_124_300,yes5_124_292,yes5_124_290,yes5_124_285,yes5_124_280,yes5_124_278,yes5_124_270,yes5_124_264,yes5_124_260,yes5_124_259,yes5_124_250,yes5_124_240,yes5_124_236,yes5_124_230,yes5_124_222,yes5_124_220,yes5_124_215,yes5_124_210,yes5_124_208,yes5_124_200,yes5_124_194,yes5_124_190,yes5_124_189,yes5_124_180,yes5_124_170,yes5_124_166,yes5_124_160,yes5_124_152,yes5_124_150,yes5_124_145,yes5_124_140,yes5_124_138,yes5_124_130,yes5_124_120,yes5_124_110,yes5_124_100,yes5_124_96,yes5_124_90,yes5_124_82,yes5_124_80,yes5_124_75,yes5_124_70,yes5_124_68,yes5_124_60,yes5_124_54,yes5_124_50,yes5_124_49,yes5_124_40,yes5_124_30,yes5_124_26,yes5_124_20,yes5_124_12,True.intro⟩
#print axioms closed5_124
end Mod420.Check.Triples.Numeric
