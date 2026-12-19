import GapIntervalSegmentMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntervalSegmentMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntervalSegmentMaps "article.tex" using GapIntervalSegmentMaps.Proofs
