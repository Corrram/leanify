import GapUnblockJB550.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB550.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB550 "article.tex" using GapUnblockJB550.Proofs
