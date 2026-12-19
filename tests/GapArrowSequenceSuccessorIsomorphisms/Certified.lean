import GapArrowSequenceSuccessorIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArrowSequenceSuccessorIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArrowSequenceSuccessorIsomorphisms "article.tex" using GapArrowSequenceSuccessorIsomorphisms.Proofs
