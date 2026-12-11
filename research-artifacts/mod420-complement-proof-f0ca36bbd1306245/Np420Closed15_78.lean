import Np420Tri15_78_00
import Np420Tri15_78_01
import Np420Tri15_78_02
import Np420Tri15_78_03
import Np420Tri15_78_04
import Np420Tri15_78_05
import Np420Tri15_78_06
import Np420Tri15_78_07
import Np420Tri15_78_08
import Np420Tri15_78_09
import Np420Tri15_78_10
import Np420Tri15_78_11
namespace Mod420.Check.Triples.Numeric
private def xs15_78 : List Nat := [414, 413, 410, 400, 390, 386, 380, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 133, 130, 120, 110, 106, 100, 92, 90, 85, 80, 70, 64, 60, 50, 40, 36, 22, 20, 10, 8]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_78 : members 420 (pool 15 78) = xs15_78 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_78 : verifyTriple 15 78 = true := by
  apply verify_of_first
  rw [domain15_78]
  apply fromEvery
  exact ⟨yes15_78_414,yes15_78_413,yes15_78_410,yes15_78_400,yes15_78_390,yes15_78_386,yes15_78_380,yes15_78_370,yes15_78_365,yes15_78_360,yes15_78_358,yes15_78_350,yes15_78_344,yes15_78_343,yes15_78_340,yes15_78_330,yes15_78_320,yes15_78_316,yes15_78_310,yes15_78_302,yes15_78_300,yes15_78_295,yes15_78_290,yes15_78_288,yes15_78_280,yes15_78_274,yes15_78_273,yes15_78_270,yes15_78_260,yes15_78_250,yes15_78_246,yes15_78_240,yes15_78_232,yes15_78_230,yes15_78_225,yes15_78_220,yes15_78_218,yes15_78_210,yes15_78_204,yes15_78_203,yes15_78_200,yes15_78_190,yes15_78_180,yes15_78_176,yes15_78_170,yes15_78_162,yes15_78_160,yes15_78_155,yes15_78_150,yes15_78_148,yes15_78_140,yes15_78_134,yes15_78_133,yes15_78_130,yes15_78_120,yes15_78_110,yes15_78_106,yes15_78_100,yes15_78_92,yes15_78_90,yes15_78_85,yes15_78_80,yes15_78_70,yes15_78_64,yes15_78_60,yes15_78_50,yes15_78_40,yes15_78_36,yes15_78_22,yes15_78_20,yes15_78_10,yes15_78_8,True.intro⟩
#print axioms closed15_78
end Mod420.Check.Triples.Numeric
