import GapUnblockJB1215.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1215.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1215 "article.tex" using GapUnblockJB1215.Proofs
