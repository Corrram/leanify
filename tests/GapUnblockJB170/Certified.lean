import GapUnblockJB170.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB170.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB170 "article.tex" using GapUnblockJB170.Proofs
