import GapUnblockJB646.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB646.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB646 "article.tex" using GapUnblockJB646.Proofs
