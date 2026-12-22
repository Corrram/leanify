import GapUnblockJB1436.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1436.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1436 "article.tex" using GapUnblockJB1436.Proofs
