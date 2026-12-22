import GapUnblockJB790.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB790.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB790 "article.tex" using GapUnblockJB790.Proofs
