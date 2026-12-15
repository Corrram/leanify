import GapUnblockQA7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA7 "article.tex" using GapUnblockQA7.Proofs
