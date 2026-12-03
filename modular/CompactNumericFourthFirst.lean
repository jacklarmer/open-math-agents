import PairIndex
import MergeFacts
import FinishIndex
import CompleteShape
import OutsideAffineModel
import CliqueOutsideFirst
import FirstCacheClose
import FirstCacheLiterals
namespace Mod330.CompactNumericFourthFirst
open OutsideModel OutsideSectors PairView AllFacts
private abbrev F := OutsideAffineModel.finish true (CliqueGraph.firstMarked CliqueGraph.outsideThree)
private abbrev P (p : Nat × Nat) :=
  sector advance trim F 1 start outs ins p.1 p.2 = 0
private def comp (p q : Nat × Nat) := decide (330*p.1+p.2 ≤ 330*q.1+q.2)

private def keys0 : List (Nat × Nat) := [(5,319),(8,305),(8,308),(11,305),(11,308),(14,305),(14,328),(25,319),(25,325),(25,328),(28,325),(28,328),(35,325),(38,305),(38,328),(55,325),(55,328),(58,325),(58,328),(65,325),(68,305),(68,328),(77,322),(77,325),(80,325),(80,328),(85,325),(85,328),(88,325),(88,328),(95,325),(98,305),(98,328),(115,325),(115,328),(118,325),(118,328),(121,325),(121,328),(124,325),(124,328),(125,325),(128,305),(128,328),(143,325),(143,328),(145,325),(145,328),(146,305),(146,328),(148,325),(148,328),(155,325),(158,305),(158,328),(175,325),(175,328),(178,325),(178,328),(185,325),(185,328),(187,325),(187,328),(188,305),(188,328),(190,325),(190,328),(205,325),(205,328),(208,325),(208,328),(209,308),(209,325),(212,305),(212,328),(215,319),(218,305),(218,322),(235,325),(235,328),(238,325),(238,328),(245,322),(245,325),(248,325),(248,328),(253,325),(253,328),(256,325),(256,328),(265,325),(265,328),(268,325),(268,328),(275,325),(278,305),(278,328),(295,325),(295,328),(298,325),(298,328),(305,325),(308,328),(319,325),(319,328),(322,328)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals0 : Every P keys0 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 0 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys1 : List (Nat × Nat) := [(5,305),(5,308),(8,298),(11,295),(14,308),(25,322),(28,319),(28,322),(35,308),(35,319),(38,322),(55,322),(58,322),(65,308),(65,319),(68,322),(77,278),(77,319),(80,305),(80,322),(85,322),(88,322),(95,308),(95,319),(98,322),(115,322),(118,322),(121,322),(124,322),(125,308),(125,319),(128,322),(145,322),(146,322),(148,322),(155,308),(155,319),(158,322),(175,322),(178,322),(187,322),(188,322),(190,322),(205,322),(208,322),(209,305),(212,308),(215,305),(215,308),(218,308),(235,322),(238,322),(245,319),(248,305),(248,322),(253,322),(256,322),(265,322),(268,322),(275,308),(275,319),(278,322),(295,322),(298,322),(305,319),(308,319),(308,322)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals1 : Every P keys1 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 1 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys2 : List (Nat × Nat) := [(5,278),(5,295),(8,275),(8,278),(11,278),(14,275),(14,298),(35,278),(35,305),(38,275),(38,308),(55,295),(55,305),(55,319),(58,319),(65,278),(65,305),(68,275),(68,308),(77,305),(77,308),(80,275),(80,308),(85,319),(88,319),(95,278),(95,305),(98,275),(98,308),(115,305),(115,319),(118,305),(118,319),(121,305),(121,319),(124,319),(125,278),(125,305),(128,275),(128,308),(143,305),(143,308),(143,319),(145,305),(145,319),(146,275),(146,308),(148,319),(155,305),(158,275),(158,308),(175,305),(175,319),(178,319),(185,305),(185,308),(185,319),(187,305),(187,319),(188,275),(188,308),(190,305),(190,319),(205,305),(205,319),(208,319),(209,278),(209,295),(212,275),(212,298),(215,278),(215,295),(218,295),(218,298),(235,305),(235,319),(238,319),(245,305),(245,308),(248,308),(253,305),(253,319),(256,319),(265,305),(265,319),(268,319),(275,305),(278,308),(295,305),(295,319),(298,319)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals2 : Every P keys2 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 2 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys3 : List (Nat × Nat) := [(5,275),(8,268),(11,265),(11,275),(25,275),(25,278),(25,295),(28,278),(28,298),(35,275),(38,278),(55,308),(58,295),(58,308),(65,295),(68,298),(77,275),(80,278),(85,265),(85,275),(85,295),(88,275),(88,278),(88,298),(95,295),(98,298),(118,308),(121,308),(124,308),(125,295),(128,298),(146,245),(146,298),(148,308),(155,278),(155,295),(155,298),(158,298),(178,308),(185,275),(185,278),(187,308),(188,278),(190,308),(208,308),(215,275),(218,275),(218,278),(238,308),(245,278),(248,275),(253,275),(253,278),(253,308),(256,278),(256,308),(268,308),(275,295),(278,298),(298,308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals3 : Every P keys3 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 3 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys4 : List (Nat × Nat) := [(5,248),(5,265),(8,245),(8,248),(8,256),(11,248),(11,256),(14,245),(14,268),(14,278),(25,298),(28,295),(35,265),(38,268),(55,298),(58,298),(65,275),(68,278),(77,248),(77,295),(80,295),(80,298),(85,256),(85,298),(88,295),(95,275),(98,278),(115,275),(115,295),(115,298),(118,298),(124,278),(124,295),(125,275),(128,278),(143,278),(143,295),(143,298),(145,275),(145,295),(145,298),(146,215),(148,278),(148,295),(148,298),(155,275),(158,278),(175,275),(175,295),(175,298),(178,278),(178,295),(178,298),(188,256),(188,265),(188,268),(205,275),(205,295),(205,298),(208,278),(208,295),(208,298),(209,265),(209,275),(212,268),(212,278),(215,265),(218,256),(235,275),(235,295),(235,298),(238,278),(238,295),(238,298),(245,256),(245,275),(245,295),(248,256),(248,278),(248,298),(256,295),(265,275),(265,295),(265,298),(268,278),(268,295),(268,298)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals4 : Every P keys4 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 4 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys5 : List (Nat × Nat) := [(5,245),(14,256),(25,265),(28,268),(38,256),(55,265),(58,268),(68,256),(85,253),(85,268),(88,256),(88,268),(95,265),(98,268),(118,278),(118,295),(121,275),(121,295),(121,298),(124,298),(125,265),(125,268),(128,268),(143,275),(146,268),(146,278),(158,256),(185,265),(187,275),(187,295),(187,298),(190,275),(190,278),(190,295),(190,298),(212,245),(212,256),(215,248),(218,268),(253,295),(253,298),(256,298)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals5 : Every P keys5 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 5 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys6 : List (Nat × Nat) := [(8,253),(11,245),(11,253),(14,215),(28,215),(28,265),(35,215),(35,218),(35,245),(35,248),(38,215),(38,218),(58,265),(65,245),(65,248),(77,245),(77,265),(80,245),(80,248),(85,215),(88,253),(88,265),(95,248),(98,256),(115,256),(115,265),(115,268),(118,268),(124,265),(128,256),(143,245),(143,248),(145,256),(145,265),(145,268),(146,209),(146,248),(148,265),(148,268),(155,245),(158,235),(158,238),(175,265),(175,268),(178,265),(178,268),(185,245),(188,253),(205,265),(205,268),(208,265),(208,268),(209,248),(215,245),(215,253),(218,253),(235,265),(235,268),(238,265),(238,268),(245,253),(245,265),(248,253),(248,268),(256,265)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals6 : Every P keys6 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 6 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys7 : List (Nat × Nat) := [(5,212),(5,235),(5,253),(8,215),(8,238),(11,235),(14,238),(14,248),(25,212),(25,215),(25,268),(28,212),(35,212),(35,235),(35,253),(38,245),(38,248),(38,253),(55,268),(65,212),(65,215),(65,235),(65,253),(68,215),(68,245),(68,248),(68,253),(77,212),(77,218),(80,265),(80,268),(85,209),(95,212),(95,215),(95,245),(98,215),(98,245),(118,265),(121,268),(125,215),(125,245),(125,248),(128,215),(128,245),(143,265),(143,268),(146,238),(155,212),(155,215),(155,235),(155,248),(158,245),(158,248),(158,253),(185,212),(185,215),(185,218),(185,248),(185,253),(187,212),(187,215),(187,268),(188,248),(209,218),(209,235),(209,253),(212,238),(215,235),(218,248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals7 : Every P keys7 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 7 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys8 : List (Nat × Nat) := [(5,215),(5,218),(8,218),(11,212),(14,209),(25,209),(25,235),(25,253),(25,256),(28,218),(28,238),(28,253),(28,256),(38,238),(55,215),(55,253),(55,256),(58,245),(58,248),(58,253),(58,256),(65,218),(68,218),(68,238),(77,235),(80,215),(85,235),(88,209),(88,212),(88,238),(95,218),(95,253),(98,218),(98,248),(98,253),(115,209),(115,235),(115,253),(118,256),(121,256),(121,265),(124,268),(125,212),(128,218),(128,248),(128,253),(143,215),(143,218),(145,215),(145,253),(146,218),(148,253),(148,256),(155,253),(158,215),(158,218),(175,215),(175,235),(175,238),(175,256),(178,235),(178,238),(185,235),(187,209),(187,265),(188,215),(188,218),(188,245),(190,265),(190,268),(205,215),(205,256),(209,215),(209,245),(212,248),(218,245),(235,256),(253,265),(253,268),(256,268)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals8 : Every P keys8 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 8 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys9 : List (Nat × Nat) := [(8,209),(11,218),(38,209),(55,209),(55,235),(55,245),(58,212),(58,238),(68,209),(77,215),(80,218),(88,218),(98,209),(115,238),(115,245),(118,253),(121,253),(124,245),(124,248),(124,253),(125,218),(125,253),(128,209),(143,212),(145,209),(145,245),(146,208),(146,212),(148,212),(148,248),(155,218),(158,209),(175,209),(175,245),(178,212),(178,248),(187,245),(187,256),(188,209),(188,238),(190,215),(190,245),(190,248),(205,209),(205,245),(208,212),(208,248),(218,238),(235,245),(238,248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals9 : Every P keys9 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 9 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys10 : List (Nat × Nat) := [(5,205),(8,208),(11,205),(11,215),(14,208),(14,218),(28,235),(35,205),(58,218),(65,205),(65,208),(80,235),(80,238),(85,238),(118,235),(118,238),(118,248),(121,238),(121,245),(124,235),(124,256),(143,209),(143,235),(143,238),(145,235),(145,238),(146,185),(148,218),(148,235),(148,238),(155,209),(175,253),(178,218),(178,253),(178,256),(185,209),(190,212),(190,256),(205,235),(205,238),(205,253),(208,218),(208,235),(208,238),(208,253),(208,256),(212,218),(235,253),(238,253),(238,256)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals10 : Every P keys10 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 10 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys11 : List (Nat × Nat) := [(5,185),(8,185),(8,188),(8,212),(25,205),(25,238),(28,146),(28,208),(38,208),(38,212),(55,238),(58,235),(68,188),(68,208),(68,212),(77,188),(77,205),(80,212),(85,205),(88,208),(88,235),(98,158),(98,175),(98,178),(98,212),(118,208),(124,218),(124,238),(125,187),(128,212),(145,205),(145,208),(146,178),(148,205),(155,205),(158,212),(185,205),(187,238),(187,253),(188,212),(190,218)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals11 : Every P keys11 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 11 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys12 : List (Nat × Nat) := [(5,146),(5,188),(5,209),(11,209),(14,185),(14,212),(25,146),(35,146),(35,155),(35,175),(35,178),(35,209),(55,205),(58,208),(65,185),(65,187),(65,188),(65,209),(68,145),(68,148),(68,185),(77,175),(77,209),(80,209),(85,185),(85,208),(95,155),(95,175),(95,185),(95,187),(95,209),(98,188),(115,205),(115,208),(118,146),(121,146),(121,208),(124,205),(125,185),(125,209),(128,188),(143,205),(143,208),(146,148),(146,155),(155,187),(155,188),(158,208),(175,208),(178,205),(185,187),(187,208),(188,208),(190,253)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals12 : Every P keys12 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 12 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys13 : List (Nat × Nat) := [(5,145),(5,148),(5,187),(8,148),(8,158),(8,178),(11,146),(11,175),(11,187),(11,188),(14,178),(28,188),(28,205),(35,187),(35,188),(38,155),(38,158),(38,178),(38,185),(55,208),(58,146),(58,205),(65,125),(77,145),(77,158),(85,155),(88,146),(95,158),(95,188),(98,185),(115,185),(118,188),(118,205),(121,185),(121,235),(125,155),(125,190),(128,158),(128,178),(128,185),(148,187),(148,208),(155,185),(158,188),(175,205),(178,208),(187,235),(190,235),(190,238)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals13 : Every P keys13 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 13 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys14 : List (Nat × Nat) := [(5,155),(5,175),(11,145),(14,148),(14,155),(25,185),(25,208),(28,158),(28,187),(35,158),(35,185),(38,188),(55,185),(58,188),(65,145),(65,146),(65,190),(68,128),(77,185),(80,185),(80,188),(80,205),(80,208),(88,188),(88,205),(95,145),(95,146),(95,190),(98,155),(115,155),(118,158),(118,187),(121,155),(124,146),(124,188),(124,208),(125,146),(125,158),(125,175),(125,188),(128,148),(128,190),(143,185),(143,188),(145,155),(146,188),(148,158),(155,190),(158,185),(175,185),(178,187),(178,188),(185,190),(190,205)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals14 : Every P keys14 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 14 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys15 : List (Nat × Nat) := [(5,158),(5,190),(8,155),(8,190),(11,158),(11,185),(14,190),(25,155),(25,175),(25,187),(28,178),(28,190),(35,190),(55,155),(58,158),(65,128),(65,155),(68,155),(68,158),(68,190),(77,146),(80,175),(80,178),(85,175),(85,190),(88,158),(88,178),(98,148),(98,190),(118,178),(121,205),(124,158),(124,187),(125,145),(128,155),(143,175),(143,178),(145,190),(148,190),(187,205),(190,208)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals15 : Every P keys15 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 15 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys16 : List (Nat × Nat) := [(5,125),(8,85),(11,85),(14,188),(25,145),(25,190),(28,118),(28,148),(38,115),(38,143),(38,190),(55,175),(58,178),(58,187),(65,158),(68,125),(77,85),(77,155),(80,155),(80,158),(85,125),(85,145),(85,178),(85,187),(88,148),(88,187),(88,190),(115,175),(115,178),(115,190),(118,148),(118,190),(121,187),(121,190),(143,155),(143,158),(145,175),(145,178),(146,158),(148,175),(148,178),(158,190),(175,190),(188,190)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals16 : Every P keys16 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 16 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys17 : List (Nat × Nat) := [(8,128),(8,143),(8,146),(11,115),(11,128),(11,155),(14,125),(28,121),(28,128),(28,175),(35,125),(35,143),(38,118),(38,128),(38,146),(55,145),(55,178),(55,190),(58,148),(58,175),(58,190),(77,98),(77,115),(77,128),(80,145),(80,148),(115,125),(115,145),(115,187),(118,128),(118,175),(121,178),(124,128),(124,175),(143,145),(143,148),(145,187),(175,187),(178,190)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals17 : Every P keys17 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 17 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys18 : List (Nat × Nat) := [(5,128),(5,143),(8,77),(8,124),(8,125),(11,143),(14,77),(14,95),(14,118),(14,158),(25,115),(25,124),(25,178),(28,143),(35,95),(35,115),(38,124),(55,125),(55,187),(58,128),(77,121),(85,95),(85,148),(88,128),(88,175),(95,115),(95,121),(95,128),(115,148),(121,125),(124,190),(128,143)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals18 : Every P keys18 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 18 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys19 : List (Nat × Nat) := [(5,85),(8,88),(8,98),(11,88),(25,125),(25,143),(28,145),(35,121),(35,128),(38,77),(38,125),(55,148),(58,145),(65,115),(65,121),(65,143),(68,124),(68,143),(68,146),(77,88),(85,143),(88,118),(95,125),(98,124),(98,128),(118,143),(118,145),(121,143),(121,148),(124,145),(125,143),(128,146)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals19 : Every P keys19 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 19 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys20 : List (Nat × Nat) := [(5,95),(5,121),(8,95),(11,98),(14,88),(14,143),(25,118),(25,148),(28,115),(35,85),(38,95),(38,98),(55,85),(55,95),(58,88),(58,143),(65,85),(65,95),(65,98),(68,77),(68,98),(68,118),(85,124),(88,143),(88,145),(95,143),(98,118),(98,125),(98,143),(98,146),(115,143),(121,175)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals20 : Every P keys20 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 20 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys21 : List (Nat × Nat) := [(14,128),(14,146),(25,95),(28,98),(28,124),(35,98),(55,77),(55,124),(55,143),(58,118),(68,95),(80,95),(85,115),(85,118),(115,124),(124,178)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals21 : Every P keys21 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 21 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys22 : List (Nat × Nat) := [(5,98),(11,125),(25,77),(25,121),(55,115),(58,85),(58,98),(77,125),(77,143),(80,115),(80,125),(80,128),(80,146),(88,98),(121,145)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals22 : Every P keys22 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 22 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys23 : List (Nat × Nat) := [(8,68),(14,65),(25,55),(38,88),(55,88),(58,121),(68,88),(77,95),(80,85),(80,98),(80,118),(88,121),(124,148)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals23 : Every P keys23 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 23 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys24 : List (Nat × Nat) := [(5,65),(14,58),(14,98),(25,85),(28,58),(28,68),(35,65),(35,68),(35,80),(38,68),(38,80),(55,118),(58,115),(80,124),(88,115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals24 : Every P keys24 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 24 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys25 : List (Nat × Nat) := [(5,80),(8,38),(8,58),(8,80),(11,55),(11,68),(11,77),(11,80),(11,95),(14,28),(14,35),(28,88),(55,65),(58,68),(65,80),(85,121)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals25 : Every P keys25 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 25 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys26 : List (Nat × Nat) := [(5,35),(5,38),(5,55),(5,68),(5,77),(8,28),(8,65),(14,80),(25,65),(28,38),(28,55),(28,85),(35,55),(35,77),(38,58),(38,65),(58,124),(65,77),(68,80),(80,88),(88,124)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals26 : Every P keys26 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 26 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys27 : List (Nat × Nat) := [(11,38),(14,25),(25,58),(55,121),(115,121),(118,124)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals27 : Every P keys27 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 27 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys28 : List (Nat × Nat) := [(5,14),(8,35),(11,25),(25,35),(55,80),(80,143)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals28 : Every P keys28 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 28 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys29 : List (Nat × Nat) := [(5,25),(14,68),(25,80),(28,80)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals29 : Every P keys29 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 29 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys30 : List (Nat × Nat) := [(11,65),(25,88),(58,80)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals30 : Every P keys30 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 30 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys32 : List (Nat × Nat) := [(14,38)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals32 : Every P keys32 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 32 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys33 : List (Nat × Nat) := [(11,35)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals33 : Every P keys33 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 33 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys35 : List (Nat × Nat) := [(8,14)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals35 : Every P keys35 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 35 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys37 : List (Nat × Nat) := [(5,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem vals37 : Every P keys37 := by
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma =>
    apply FirstCache.close_below F 37 _ _ _ (FirstCache.literal_correct _) (by decide +kernel)
    repeat' apply And.intro
    all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def keys := (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys0 keys1) (MergeFacts.merge comp keys2 keys3)) (MergeFacts.merge comp (MergeFacts.merge comp keys4 keys5) (MergeFacts.merge comp keys6 keys7))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys8 keys9) (MergeFacts.merge comp keys10 keys11)) (MergeFacts.merge comp (MergeFacts.merge comp keys12 keys13) (MergeFacts.merge comp keys14 keys15)))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys16 keys17) (MergeFacts.merge comp keys18 keys19)) (MergeFacts.merge comp (MergeFacts.merge comp keys20 keys21) (MergeFacts.merge comp keys22 keys23))) (MergeFacts.merge comp (MergeFacts.merge comp (MergeFacts.merge comp keys24 keys25) (MergeFacts.merge comp keys26 keys27)) (MergeFacts.merge comp (MergeFacts.merge comp keys28 keys29) (MergeFacts.merge comp keys30 keys32))))) (MergeFacts.merge comp (MergeFacts.merge comp keys33 keys35) keys37))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_checked : Every P keys := (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals0 vals1) (MergeFacts.merge_facts comp vals2 vals3)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals4 vals5) (MergeFacts.merge_facts comp vals6 vals7))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals8 vals9) (MergeFacts.merge_facts comp vals10 vals11)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals12 vals13) (MergeFacts.merge_facts comp vals14 vals15)))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals16 vals17) (MergeFacts.merge_facts comp vals18 vals19)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals20 vals21) (MergeFacts.merge_facts comp vals22 vals23))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals24 vals25) (MergeFacts.merge_facts comp vals26 vals27)) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals28 vals29) (MergeFacts.merge_facts comp vals30 vals32))))) (MergeFacts.merge_facts comp (MergeFacts.merge_facts comp vals33 vals35) vals37))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover : domain advance trim start outs = keys := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete : OutsideScan.count advance trim F 3 start outs ins = 0 :=
  CompleteShape.of_domain F keys cover all_checked
end Mod330.CompactNumericFourthFirst
