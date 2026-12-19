import GapUnblockJB696.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB696.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB696 "article.tex" using GapUnblockJB696.Proofs
