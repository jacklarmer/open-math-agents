import Np420Tri15_36_00
import Np420Tri15_36_01
import Np420Tri15_36_02
import Np420Tri15_36_03
import Np420Tri15_36_04
import Np420Tri15_36_05
import Np420Tri15_36_06
import Np420Tri15_36_07
import Np420Tri15_36_08
import Np420Tri15_36_09
import Np420Tri15_36_10
import Np420Tri15_36_11
namespace Mod420.Check.Triples.Numeric
private def xs15_36 : List Nat := [410, 400, 390, 386, 380, 372, 371, 370, 365, 360, 358, 350, 344, 340, 330, 320, 316, 310, 302, 301, 300, 295, 290, 288, 280, 274, 270, 260, 250, 246, 240, 232, 231, 230, 225, 220, 218, 210, 204, 200, 190, 180, 176, 170, 162, 161, 160, 155, 150, 148, 140, 134, 130, 120, 110, 106, 100, 92, 91, 90, 85, 80, 78, 70, 64, 60, 50, 40, 22, 20, 10, 8]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_36 : members 420 (pool 15 36) = xs15_36 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_36 : verifyTriple 15 36 = true := by
  apply verify_of_first
  rw [domain15_36]
  apply fromEvery
  exact ⟨yes15_36_410,yes15_36_400,yes15_36_390,yes15_36_386,yes15_36_380,yes15_36_372,yes15_36_371,yes15_36_370,yes15_36_365,yes15_36_360,yes15_36_358,yes15_36_350,yes15_36_344,yes15_36_340,yes15_36_330,yes15_36_320,yes15_36_316,yes15_36_310,yes15_36_302,yes15_36_301,yes15_36_300,yes15_36_295,yes15_36_290,yes15_36_288,yes15_36_280,yes15_36_274,yes15_36_270,yes15_36_260,yes15_36_250,yes15_36_246,yes15_36_240,yes15_36_232,yes15_36_231,yes15_36_230,yes15_36_225,yes15_36_220,yes15_36_218,yes15_36_210,yes15_36_204,yes15_36_200,yes15_36_190,yes15_36_180,yes15_36_176,yes15_36_170,yes15_36_162,yes15_36_161,yes15_36_160,yes15_36_155,yes15_36_150,yes15_36_148,yes15_36_140,yes15_36_134,yes15_36_130,yes15_36_120,yes15_36_110,yes15_36_106,yes15_36_100,yes15_36_92,yes15_36_91,yes15_36_90,yes15_36_85,yes15_36_80,yes15_36_78,yes15_36_70,yes15_36_64,yes15_36_60,yes15_36_50,yes15_36_40,yes15_36_22,yes15_36_20,yes15_36_10,yes15_36_8,True.intro⟩
#print axioms closed15_36
end Mod420.Check.Triples.Numeric
