import GapUnblockJB222.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB222.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB222 "article.tex" using GapUnblockJB222.Proofs
