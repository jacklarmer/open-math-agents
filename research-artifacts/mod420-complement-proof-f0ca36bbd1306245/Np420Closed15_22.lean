import Np420Tri15_22_00
import Np420Tri15_22_01
import Np420Tri15_22_02
import Np420Tri15_22_03
import Np420Tri15_22_04
import Np420Tri15_22_05
import Np420Tri15_22_06
import Np420Tri15_22_07
import Np420Tri15_22_08
import Np420Tri15_22_09
import Np420Tri15_22_10
import Np420Tri15_22_11
namespace Mod420.Check.Triples.Numeric
private def xs15_22 : List Nat := [414, 410, 400, 390, 386, 380, 372, 370, 365, 360, 358, 357, 350, 344, 340, 330, 320, 316, 310, 302, 300, 295, 290, 288, 287, 280, 274, 270, 260, 250, 246, 240, 232, 230, 225, 220, 218, 217, 210, 204, 200, 190, 180, 176, 170, 162, 160, 155, 150, 148, 147, 140, 134, 130, 120, 110, 106, 100, 92, 90, 85, 80, 78, 77, 70, 64, 60, 50, 40, 36, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_22 : members 420 (pool 15 22) = xs15_22 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_22 : verifyTriple 15 22 = true := by
  apply verify_of_first
  rw [domain15_22]
  apply fromEvery
  exact ⟨yes15_22_414,yes15_22_410,yes15_22_400,yes15_22_390,yes15_22_386,yes15_22_380,yes15_22_372,yes15_22_370,yes15_22_365,yes15_22_360,yes15_22_358,yes15_22_357,yes15_22_350,yes15_22_344,yes15_22_340,yes15_22_330,yes15_22_320,yes15_22_316,yes15_22_310,yes15_22_302,yes15_22_300,yes15_22_295,yes15_22_290,yes15_22_288,yes15_22_287,yes15_22_280,yes15_22_274,yes15_22_270,yes15_22_260,yes15_22_250,yes15_22_246,yes15_22_240,yes15_22_232,yes15_22_230,yes15_22_225,yes15_22_220,yes15_22_218,yes15_22_217,yes15_22_210,yes15_22_204,yes15_22_200,yes15_22_190,yes15_22_180,yes15_22_176,yes15_22_170,yes15_22_162,yes15_22_160,yes15_22_155,yes15_22_150,yes15_22_148,yes15_22_147,yes15_22_140,yes15_22_134,yes15_22_130,yes15_22_120,yes15_22_110,yes15_22_106,yes15_22_100,yes15_22_92,yes15_22_90,yes15_22_85,yes15_22_80,yes15_22_78,yes15_22_77,yes15_22_70,yes15_22_64,yes15_22_60,yes15_22_50,yes15_22_40,yes15_22_36,yes15_22_20,yes15_22_10,True.intro⟩
#print axioms closed15_22
end Mod420.Check.Triples.Numeric
