import GapUnblockJB2098.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2098.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2098 "article.tex" using GapUnblockJB2098.Proofs
