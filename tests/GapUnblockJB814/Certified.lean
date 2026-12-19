import GapUnblockJB814.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB814.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB814 "article.tex" using GapUnblockJB814.Proofs
