import GapUnblockJB467.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB467.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB467 "article.tex" using GapUnblockJB467.Proofs
