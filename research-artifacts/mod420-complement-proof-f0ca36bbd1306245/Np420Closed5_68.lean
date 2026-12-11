import Np420Tri5_68_00
import Np420Tri5_68_01
import Np420Tri5_68_02
import Np420Tri5_68_03
import Np420Tri5_68_04
import Np420Tri5_68_05
import Np420Tri5_68_06
import Np420Tri5_68_07
import Np420Tri5_68_08
import Np420Tri5_68_09
import Np420Tri5_68_10
import Np420Tri5_68_11
namespace Mod420.Check.Triples.Numeric
private def xs5_68 : List Nat := [418, 413, 410, 404, 400, 390, 380, 376, 370, 360, 355, 350, 348, 343, 340, 334, 330, 320, 310, 306, 300, 292, 290, 285, 280, 278, 273, 270, 264, 260, 250, 240, 236, 230, 222, 220, 215, 210, 208, 203, 200, 194, 190, 180, 170, 166, 160, 152, 150, 145, 140, 138, 133, 130, 124, 120, 110, 100, 96, 90, 82, 80, 75, 70, 60, 54, 50, 40, 30, 26, 20, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_68 : members 420 (pool 5 68) = xs5_68 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_68 : verifyTriple 5 68 = true := by
  apply verify_of_first
  rw [domain5_68]
  apply fromEvery
  exact ⟨yes5_68_418,yes5_68_413,yes5_68_410,yes5_68_404,yes5_68_400,yes5_68_390,yes5_68_380,yes5_68_376,yes5_68_370,yes5_68_360,yes5_68_355,yes5_68_350,yes5_68_348,yes5_68_343,yes5_68_340,yes5_68_334,yes5_68_330,yes5_68_320,yes5_68_310,yes5_68_306,yes5_68_300,yes5_68_292,yes5_68_290,yes5_68_285,yes5_68_280,yes5_68_278,yes5_68_273,yes5_68_270,yes5_68_264,yes5_68_260,yes5_68_250,yes5_68_240,yes5_68_236,yes5_68_230,yes5_68_222,yes5_68_220,yes5_68_215,yes5_68_210,yes5_68_208,yes5_68_203,yes5_68_200,yes5_68_194,yes5_68_190,yes5_68_180,yes5_68_170,yes5_68_166,yes5_68_160,yes5_68_152,yes5_68_150,yes5_68_145,yes5_68_140,yes5_68_138,yes5_68_133,yes5_68_130,yes5_68_124,yes5_68_120,yes5_68_110,yes5_68_100,yes5_68_96,yes5_68_90,yes5_68_82,yes5_68_80,yes5_68_75,yes5_68_70,yes5_68_60,yes5_68_54,yes5_68_50,yes5_68_40,yes5_68_30,yes5_68_26,yes5_68_20,yes5_68_12,True.intro⟩
#print axioms closed5_68
end Mod420.Check.Triples.Numeric
