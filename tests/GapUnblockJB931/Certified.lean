import GapUnblockJB931.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB931.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB931 "article.tex" using GapUnblockJB931.Proofs
