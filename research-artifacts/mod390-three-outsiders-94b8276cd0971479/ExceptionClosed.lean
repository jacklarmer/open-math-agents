import ExceptionSector0
import ExceptionSector1
import ExceptionSector2
import ExceptionSector3
import ExceptionSector4
import ExceptionSector5
import ExceptionSector6
import ExceptionSector7
import ExceptionSector8
import ExceptionSector9
import ExceptionSector10
import ExceptionSector11
import ExceptionSector12
import ExceptionSector13
import ExceptionSector14
import ExceptionSector15
import ExceptionSector16
import ExceptionSector17
import ExceptionSector18
import ExceptionSector19
import ExceptionSector20
import ExceptionSector21
import ExceptionSector22
import ExceptionSector23
namespace Mod130.Except.Cert
private def xs : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
set_option maxRecDepth 50000 in
theorem closed : Except.verify = true := by
  apply verify_of_first
  have domain : Check.members 130 (Check.initialPool 1) = xs := by decide +kernel
  rw [domain]
  apply Check.fromEvery
  exact ⟨ok128,ok127,ok126,ok125,ok124,ok123,ok122,ok121,ok120,ok119,ok118,ok117,ok116,ok115,ok114,ok113,ok112,ok111,ok110,ok109,ok108,ok107,ok106,ok105,ok104,ok103,ok102,ok101,ok100,ok99,ok98,ok97,ok96,ok95,ok94,ok93,ok92,ok91,ok90,ok89,ok88,ok87,ok86,ok85,ok84,ok83,ok82,ok81,ok80,ok79,ok78,ok77,ok76,ok75,ok74,ok73,ok72,ok71,ok70,ok69,ok68,ok67,ok66,ok65,ok64,ok63,ok62,ok61,ok60,ok59,ok58,ok57,ok56,ok55,ok54,ok53,ok52,ok51,ok50,ok49,ok48,ok47,ok46,ok45,ok44,ok43,ok42,ok41,ok40,ok39,ok38,ok37,ok36,ok35,ok34,ok33,ok32,ok31,ok30,ok29,ok28,ok27,ok26,ok25,ok24,ok23,ok22,ok21,ok20,ok19,ok18,ok17,ok16,ok15,ok14,ok13,ok12,ok11,ok10,ok9,ok8,ok7,ok6,ok5,ok4,ok3, True.intro⟩
#print axioms closed
end Mod130.Except.Cert
