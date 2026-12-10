import Segment1_0of32
import Segment1_1of32
import Segment1_2of32
import Segment1_3of32
import Segment1_4of32
import Segment1_5of32
import Segment1_6of32
import Segment1_7of32
import Segment1_8of32
import Segment1_9of32
import Segment1_10of32
import Segment1_11of32
import Segment1_12of32
import Segment1_13of32
import Segment1_14of32
import Segment1_15of32
import Segment1_16of32
import Segment1_17of32
import Segment1_18of32
import Segment1_19of32
import Segment1_20of32
import Segment1_21of32
import Segment1_22of32
import Segment1_23of32
import Segment1_24of32
import Segment1_25of32
import Segment1_26of32
import Segment1_27of32
import Segment1_28of32
import Segment1_29of32
import Segment1_30of32
import Segment1_31of32
namespace Mod130.Check.SevenCert
private def xs1 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
set_option maxRecDepth 50000 in
private theorem rootDomain1 : members 130 (initialPool 1) = xs1 := by decide +kernel
set_option maxRecDepth 50000 in
theorem closed1 : verify 1 = true := by
  apply verify_of_first
  rw [rootDomain1]
  apply fromEvery
  exact ⟨ok1_128,ok1_127,ok1_126,ok1_125,ok1_124,ok1_123,ok1_122,ok1_121,ok1_120,ok1_119,ok1_118,ok1_117,ok1_116,ok1_115,ok1_114,ok1_113,ok1_112,ok1_111,ok1_110,ok1_109,ok1_108,ok1_107,ok1_106,ok1_105,ok1_104,ok1_103,ok1_102,ok1_101,ok1_100,ok1_99,ok1_98,ok1_97,ok1_96,ok1_95,ok1_94,ok1_93,ok1_92,ok1_91,ok1_90,ok1_89,ok1_88,ok1_87,ok1_86,ok1_85,ok1_84,ok1_83,ok1_82,ok1_81,ok1_80,ok1_79,ok1_78,ok1_77,ok1_76,ok1_75,ok1_74,ok1_73,ok1_72,ok1_71,ok1_70,ok1_69,ok1_68,ok1_67,ok1_66,ok1_65,ok1_64,ok1_63,ok1_62,ok1_61,ok1_60,ok1_59,ok1_58,ok1_57,ok1_56,ok1_55,ok1_54,ok1_53,ok1_52,ok1_51,ok1_50,ok1_49,ok1_48,ok1_47,ok1_46,ok1_45,ok1_44,ok1_43,ok1_42,ok1_41,ok1_40,ok1_39,ok1_38,ok1_37,ok1_36,ok1_35,ok1_34,ok1_33,ok1_32,ok1_31,ok1_30,ok1_29,ok1_28,ok1_27,ok1_26,ok1_25,ok1_24,ok1_23,ok1_22,ok1_21,ok1_20,ok1_19,ok1_18,ok1_17,ok1_16,ok1_15,ok1_14,ok1_13,ok1_12,ok1_11,ok1_10,ok1_9,ok1_8,ok1_7,ok1_6,ok1_5,ok1_4,ok1_3, True.intro⟩
#print axioms closed1
end Mod130.Check.SevenCert
