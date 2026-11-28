enum NestedCore<Unused> {
  struct Marker {}

  enum Tag {
    case plain
  }

  static func classify(_ marker: NestedCore<Never>.Marker, _ value: Result<Int?, Never>?, _ tag: Tag) -> (NestedCore<Never>.Marker, (Int, Tag)) {
    switch value {
    case .some(.success(.some(let count))):
      return (marker, (count, tag))
    case .some(.success(.none)):
      return (marker, (1, .plain))
    case _:
      return (marker, (0, tag))
    }
  }
}

extension NestedCore.Marker: Sendable {}

extension NestedCore.Tag: Sendable {}
