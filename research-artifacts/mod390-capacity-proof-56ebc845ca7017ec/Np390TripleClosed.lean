import Np390Tri5_96_0of12
import Np390Tri5_96_1of12
import Np390Tri5_96_2of12
import Np390Tri5_96_3of12
import Np390Tri5_96_4of12
import Np390Tri5_96_5of12
import Np390Tri5_96_6of12
import Np390Tri5_96_7of12
import Np390Tri5_96_8of12
import Np390Tri5_96_9of12
import Np390Tri5_96_10of12
import Np390Tri5_96_11of12
import Np390Tri5_226_0of12
import Np390Tri5_226_1of12
import Np390Tri5_226_2of12
import Np390Tri5_226_3of12
import Np390Tri5_226_4of12
import Np390Tri5_226_5of12
import Np390Tri5_226_6of12
import Np390Tri5_226_7of12
import Np390Tri5_226_8of12
import Np390Tri5_226_9of12
import Np390Tri5_226_10of12
import Np390Tri5_226_11of12
import Np390Tri5_356_0of12
import Np390Tri5_356_1of12
import Np390Tri5_356_2of12
import Np390Tri5_356_3of12
import Np390Tri5_356_4of12
import Np390Tri5_356_5of12
import Np390Tri5_356_6of12
import Np390Tri5_356_7of12
import Np390Tri5_356_8of12
import Np390Tri5_356_9of12
import Np390Tri5_356_10of12
import Np390Tri5_356_11of12
import Np390Tri15_106_0of12
import Np390Tri15_106_1of12
import Np390Tri15_106_2of12
import Np390Tri15_106_3of12
import Np390Tri15_106_4of12
import Np390Tri15_106_5of12
import Np390Tri15_106_6of12
import Np390Tri15_106_7of12
import Np390Tri15_106_8of12
import Np390Tri15_106_9of12
import Np390Tri15_106_10of12
import Np390Tri15_106_11of12
import Np390Tri15_236_0of12
import Np390Tri15_236_1of12
import Np390Tri15_236_2of12
import Np390Tri15_236_3of12
import Np390Tri15_236_4of12
import Np390Tri15_236_5of12
import Np390Tri15_236_6of12
import Np390Tri15_236_7of12
import Np390Tri15_236_8of12
import Np390Tri15_236_9of12
import Np390Tri15_236_10of12
import Np390Tri15_236_11of12
import Np390Tri15_366_0of12
import Np390Tri15_366_1of12
import Np390Tri15_366_2of12
import Np390Tri15_366_3of12
import Np390Tri15_366_4of12
import Np390Tri15_366_5of12
import Np390Tri15_366_6of12
import Np390Tri15_366_7of12
import Np390Tri15_366_8of12
import Np390Tri15_366_9of12
import Np390Tri15_366_10of12
import Np390Tri15_366_11of12
namespace Mod390.Check.Triples.Numeric
private def xs5_96 : List Nat := [382, 380, 370, 360, 356, 351, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 221, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_96 : members 390 (pool 5 96) = xs5_96 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_96 : verifyTriple 5 96 = true := by
  apply verify_of_first
  rw [domain5_96]
  apply fromEvery
  exact ⟨yes5_96_382,yes5_96_380,yes5_96_370,yes5_96_360,yes5_96_356,yes5_96_351,yes5_96_350,yes5_96_340,yes5_96_330,yes5_96_320,yes5_96_310,yes5_96_300,yes5_96_290,yes5_96_280,yes5_96_278,yes5_96_270,yes5_96_265,yes5_96_260,yes5_96_252,yes5_96_250,yes5_96_240,yes5_96_230,yes5_96_226,yes5_96_221,yes5_96_220,yes5_96_210,yes5_96_200,yes5_96_190,yes5_96_180,yes5_96_174,yes5_96_170,yes5_96_160,yes5_96_150,yes5_96_148,yes5_96_140,yes5_96_135,yes5_96_130,yes5_96_122,yes5_96_120,yes5_96_110,yes5_96_100,yes5_96_90,yes5_96_80,yes5_96_70,yes5_96_60,yes5_96_50,yes5_96_44,yes5_96_40,yes5_96_30,yes5_96_20,yes5_96_18, True.intro⟩
#print axioms closed5_96
private def xs5_226 : List Nat := [382, 380, 370, 360, 356, 351, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 91, 90, 80, 70, 60, 50, 44, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_226 : members 390 (pool 5 226) = xs5_226 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_226 : verifyTriple 5 226 = true := by
  apply verify_of_first
  rw [domain5_226]
  apply fromEvery
  exact ⟨yes5_226_382,yes5_226_380,yes5_226_370,yes5_226_360,yes5_226_356,yes5_226_351,yes5_226_350,yes5_226_340,yes5_226_330,yes5_226_320,yes5_226_310,yes5_226_304,yes5_226_300,yes5_226_290,yes5_226_280,yes5_226_278,yes5_226_270,yes5_226_265,yes5_226_260,yes5_226_252,yes5_226_250,yes5_226_240,yes5_226_230,yes5_226_220,yes5_226_210,yes5_226_200,yes5_226_190,yes5_226_180,yes5_226_170,yes5_226_160,yes5_226_150,yes5_226_148,yes5_226_140,yes5_226_135,yes5_226_130,yes5_226_122,yes5_226_120,yes5_226_110,yes5_226_100,yes5_226_96,yes5_226_91,yes5_226_90,yes5_226_80,yes5_226_70,yes5_226_60,yes5_226_50,yes5_226_44,yes5_226_40,yes5_226_30,yes5_226_20,yes5_226_18, True.intro⟩
#print axioms closed5_226
private def xs5_356 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 221, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 91, 90, 80, 70, 60, 50, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_356 : members 390 (pool 5 356) = xs5_356 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_356 : verifyTriple 5 356 = true := by
  apply verify_of_first
  rw [domain5_356]
  apply fromEvery
  exact ⟨yes5_356_382,yes5_356_380,yes5_356_370,yes5_356_360,yes5_356_350,yes5_356_340,yes5_356_330,yes5_356_320,yes5_356_310,yes5_356_304,yes5_356_300,yes5_356_290,yes5_356_280,yes5_356_278,yes5_356_270,yes5_356_265,yes5_356_260,yes5_356_252,yes5_356_250,yes5_356_240,yes5_356_230,yes5_356_226,yes5_356_221,yes5_356_220,yes5_356_210,yes5_356_200,yes5_356_190,yes5_356_180,yes5_356_174,yes5_356_170,yes5_356_160,yes5_356_150,yes5_356_148,yes5_356_140,yes5_356_135,yes5_356_130,yes5_356_122,yes5_356_120,yes5_356_110,yes5_356_100,yes5_356_96,yes5_356_91,yes5_356_90,yes5_356_80,yes5_356_70,yes5_356_60,yes5_356_50,yes5_356_40,yes5_356_30,yes5_356_20,yes5_356_18, True.intro⟩
#print axioms closed5_356
private def xs15_106 : List Nat := [380, 370, 366, 360, 351, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 221, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_106 : members 390 (pool 15 106) = xs15_106 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_106 : verifyTriple 15 106 = true := by
  apply verify_of_first
  rw [domain15_106]
  apply fromEvery
  exact ⟨yes15_106_380,yes15_106_370,yes15_106_366,yes15_106_360,yes15_106_351,yes15_106_350,yes15_106_340,yes15_106_330,yes15_106_320,yes15_106_310,yes15_106_300,yes15_106_290,yes15_106_288,yes15_106_280,yes15_106_275,yes15_106_270,yes15_106_262,yes15_106_260,yes15_106_250,yes15_106_240,yes15_106_236,yes15_106_230,yes15_106_221,yes15_106_220,yes15_106_210,yes15_106_200,yes15_106_190,yes15_106_184,yes15_106_180,yes15_106_170,yes15_106_160,yes15_106_158,yes15_106_150,yes15_106_145,yes15_106_140,yes15_106_132,yes15_106_130,yes15_106_120,yes15_106_110,yes15_106_100,yes15_106_90,yes15_106_80,yes15_106_70,yes15_106_60,yes15_106_54,yes15_106_50,yes15_106_40,yes15_106_28,yes15_106_20,yes15_106_10,yes15_106_2, True.intro⟩
#print axioms closed15_106
private def xs15_236 : List Nat := [380, 370, 366, 360, 351, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 91, 90, 80, 70, 60, 54, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_236 : members 390 (pool 15 236) = xs15_236 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_236 : verifyTriple 15 236 = true := by
  apply verify_of_first
  rw [domain15_236]
  apply fromEvery
  exact ⟨yes15_236_380,yes15_236_370,yes15_236_366,yes15_236_360,yes15_236_351,yes15_236_350,yes15_236_340,yes15_236_330,yes15_236_320,yes15_236_314,yes15_236_310,yes15_236_300,yes15_236_290,yes15_236_288,yes15_236_280,yes15_236_275,yes15_236_270,yes15_236_262,yes15_236_260,yes15_236_250,yes15_236_240,yes15_236_230,yes15_236_220,yes15_236_210,yes15_236_200,yes15_236_190,yes15_236_180,yes15_236_170,yes15_236_160,yes15_236_158,yes15_236_150,yes15_236_145,yes15_236_140,yes15_236_132,yes15_236_130,yes15_236_120,yes15_236_110,yes15_236_106,yes15_236_100,yes15_236_91,yes15_236_90,yes15_236_80,yes15_236_70,yes15_236_60,yes15_236_54,yes15_236_50,yes15_236_40,yes15_236_28,yes15_236_20,yes15_236_10,yes15_236_2, True.intro⟩
#print axioms closed15_236
private def xs15_366 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 221, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 91, 90, 80, 70, 60, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_366 : members 390 (pool 15 366) = xs15_366 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_366 : verifyTriple 15 366 = true := by
  apply verify_of_first
  rw [domain15_366]
  apply fromEvery
  exact ⟨yes15_366_380,yes15_366_370,yes15_366_360,yes15_366_350,yes15_366_340,yes15_366_330,yes15_366_320,yes15_366_314,yes15_366_310,yes15_366_300,yes15_366_290,yes15_366_288,yes15_366_280,yes15_366_275,yes15_366_270,yes15_366_262,yes15_366_260,yes15_366_250,yes15_366_240,yes15_366_236,yes15_366_230,yes15_366_221,yes15_366_220,yes15_366_210,yes15_366_200,yes15_366_190,yes15_366_184,yes15_366_180,yes15_366_170,yes15_366_160,yes15_366_158,yes15_366_150,yes15_366_145,yes15_366_140,yes15_366_132,yes15_366_130,yes15_366_120,yes15_366_110,yes15_366_106,yes15_366_100,yes15_366_91,yes15_366_90,yes15_366_80,yes15_366_70,yes15_366_60,yes15_366_50,yes15_366_40,yes15_366_28,yes15_366_20,yes15_366_10,yes15_366_2, True.intro⟩
#print axioms closed15_366
end Mod390.Check.Triples.Numeric
