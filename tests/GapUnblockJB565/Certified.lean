import GapUnblockJB565.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB565.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB565 "article.tex" using GapUnblockJB565.Proofs
