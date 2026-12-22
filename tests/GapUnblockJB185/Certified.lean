import GapUnblockJB185.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB185.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB185 "article.tex" using GapUnblockJB185.Proofs
