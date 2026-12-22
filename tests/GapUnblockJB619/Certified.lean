import GapUnblockJB619.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB619.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB619 "article.tex" using GapUnblockJB619.Proofs
