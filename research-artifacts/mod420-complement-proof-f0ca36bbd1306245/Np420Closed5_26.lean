import Np420Tri5_26_00
import Np420Tri5_26_01
import Np420Tri5_26_02
import Np420Tri5_26_03
import Np420Tri5_26_04
import Np420Tri5_26_05
import Np420Tri5_26_06
import Np420Tri5_26_07
import Np420Tri5_26_08
import Np420Tri5_26_09
import Np420Tri5_26_10
import Np420Tri5_26_11
namespace Mod420.Check.Triples.Numeric
private def xs5_26 : List Nat := [418, 410, 400, 390, 380, 376, 371, 370, 362, 360, 355, 350, 348, 340, 334, 330, 320, 310, 306, 301, 300, 292, 290, 285, 280, 278, 270, 264, 260, 250, 240, 236, 231, 230, 222, 220, 215, 210, 208, 200, 194, 190, 180, 170, 166, 161, 160, 152, 150, 145, 140, 138, 130, 124, 120, 110, 100, 96, 91, 90, 82, 80, 75, 70, 68, 60, 54, 50, 40, 30, 20, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_26 : members 420 (pool 5 26) = xs5_26 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_26 : verifyTriple 5 26 = true := by
  apply verify_of_first
  rw [domain5_26]
  apply fromEvery
  exact ⟨yes5_26_418,yes5_26_410,yes5_26_400,yes5_26_390,yes5_26_380,yes5_26_376,yes5_26_371,yes5_26_370,yes5_26_362,yes5_26_360,yes5_26_355,yes5_26_350,yes5_26_348,yes5_26_340,yes5_26_334,yes5_26_330,yes5_26_320,yes5_26_310,yes5_26_306,yes5_26_301,yes5_26_300,yes5_26_292,yes5_26_290,yes5_26_285,yes5_26_280,yes5_26_278,yes5_26_270,yes5_26_264,yes5_26_260,yes5_26_250,yes5_26_240,yes5_26_236,yes5_26_231,yes5_26_230,yes5_26_222,yes5_26_220,yes5_26_215,yes5_26_210,yes5_26_208,yes5_26_200,yes5_26_194,yes5_26_190,yes5_26_180,yes5_26_170,yes5_26_166,yes5_26_161,yes5_26_160,yes5_26_152,yes5_26_150,yes5_26_145,yes5_26_140,yes5_26_138,yes5_26_130,yes5_26_124,yes5_26_120,yes5_26_110,yes5_26_100,yes5_26_96,yes5_26_91,yes5_26_90,yes5_26_82,yes5_26_80,yes5_26_75,yes5_26_70,yes5_26_68,yes5_26_60,yes5_26_54,yes5_26_50,yes5_26_40,yes5_26_30,yes5_26_20,yes5_26_12,True.intro⟩
#print axioms closed5_26
end Mod420.Check.Triples.Numeric
