import GapUnblockJB670.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB670.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB670 "article.tex" using GapUnblockJB670.Proofs
