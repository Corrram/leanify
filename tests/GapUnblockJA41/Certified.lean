import GapUnblockJA41.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA41.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA41 "article.tex" using GapUnblockJA41.Proofs
