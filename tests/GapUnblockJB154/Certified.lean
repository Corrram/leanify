import GapUnblockJB154.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB154.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB154 "article.tex" using GapUnblockJB154.Proofs
