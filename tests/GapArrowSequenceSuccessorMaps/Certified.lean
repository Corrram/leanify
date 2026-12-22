import GapArrowSequenceSuccessorMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArrowSequenceSuccessorMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArrowSequenceSuccessorMaps "article.tex" using GapArrowSequenceSuccessorMaps.Proofs
