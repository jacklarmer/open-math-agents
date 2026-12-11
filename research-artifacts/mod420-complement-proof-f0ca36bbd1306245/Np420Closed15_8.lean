import Np420Tri15_8_00
import Np420Tri15_8_01
import Np420Tri15_8_02
import Np420Tri15_8_03
import Np420Tri15_8_04
import Np420Tri15_8_05
import Np420Tri15_8_06
import Np420Tri15_8_07
import Np420Tri15_8_08
import Np420Tri15_8_09
import Np420Tri15_8_10
import Np420Tri15_8_11
namespace Mod420.Check.Triples.Numeric
private def xs15_8 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 350, 344, 343, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 280, 274, 273, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 210, 204, 203, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 140, 134, 133, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 70, 64, 63, 60, 50, 40, 36, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_8 : members 420 (pool 15 8) = xs15_8 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_8 : verifyTriple 15 8 = true := by
  apply verify_of_first
  rw [domain15_8]
  apply fromEvery
  exact ⟨yes15_8_414,yes15_8_410,yes15_8_400,yes15_8_390,yes15_8_386,yes15_8_380,yes15_8_372,yes15_8_370,yes15_8_365,yes15_8_360,yes15_8_358,yes15_8_350,yes15_8_344,yes15_8_343,yes15_8_340,yes15_8_330,yes15_8_320,yes15_8_316,yes15_8_310,yes15_8_302,yes15_8_300,yes15_8_295,yes15_8_290,yes15_8_288,yes15_8_280,yes15_8_274,yes15_8_273,yes15_8_270,yes15_8_260,yes15_8_250,yes15_8_246,yes15_8_240,yes15_8_232,yes15_8_230,yes15_8_225,yes15_8_220,yes15_8_218,yes15_8_210,yes15_8_204,yes15_8_203,yes15_8_200,yes15_8_190,yes15_8_180,yes15_8_176,yes15_8_170,yes15_8_162,yes15_8_160,yes15_8_155,yes15_8_150,yes15_8_148,yes15_8_140,yes15_8_134,yes15_8_133,yes15_8_130,yes15_8_120,yes15_8_110,yes15_8_106,yes15_8_100,yes15_8_92,yes15_8_90,yes15_8_85,yes15_8_80,yes15_8_78,yes15_8_70,yes15_8_64,yes15_8_63,yes15_8_60,yes15_8_50,yes15_8_40,yes15_8_36,yes15_8_20,yes15_8_10,True.intro⟩
#print axioms closed15_8
end Mod420.Check.Triples.Numeric
