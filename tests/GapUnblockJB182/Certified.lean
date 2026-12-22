import GapUnblockJB182.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB182.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB182 "article.tex" using GapUnblockJB182.Proofs
