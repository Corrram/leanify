import GapUnblockQA3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA3 "article.tex" using GapUnblockQA3.Proofs
