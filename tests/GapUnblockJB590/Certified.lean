import GapUnblockJB590.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB590.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB590 "article.tex" using GapUnblockJB590.Proofs
