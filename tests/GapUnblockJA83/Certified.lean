import GapUnblockJA83.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA83.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA83 "article.tex" using GapUnblockJA83.Proofs
